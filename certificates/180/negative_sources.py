"""Generate kernel-checkable per-ruler exclusions from integer proof trees."""
import argparse
import json
from pathlib import Path
from contract_domains import root_groups

OPTIONS = """set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
"""


def encode(values, width):
    values = list(values)
    if any(x < 0 or x >= (1 << width) for x in values):
        raise ValueError("Number does not fit its field")
    return hex(sum(x << (width*i) for i,x in enumerate(values)))


def ban(pairs, value):
    for i,j in pairs:
        value |= 1 << (24*i+j)
    return value


def board(lines, name, marks, injective):
    positions = {x:i for i,x in enumerate(marks)}
    inverse = [positions.get(x,0) for x in range(181)]
    lines.extend([f"def {name} : Board := ⟨{encode(marks,8)}, {encode(inverse,5)}⟩",
                  f"theorem {injective} : Function.Injective {name}.label := boardInjective _ (by decide +kernel)"])


def source(path, imports, body, namespace="Graceful15.FixedRuler.Generated"):
    path.parent.mkdir(parents=True,exist_ok=True)
    text = "\n".join("import "+s for s in sorted(set(imports)))+"\n"+OPTIONS
    text += "\nnamespace "+namespace+"\nopen Graceful15.Family\n"
    text += "\n".join(body)+"\nend "+namespace+"\n"
    path.write_bytes(text.encode("utf-8"))


def node_statement(node,groups,q,marks,board_name,inj,emit):
    """Return the declaration, using the proof of each child only after emission."""
    tag=node[0]
    if tag in ("w","p","f"):
        if tag=="p":
            weights=[(node[1]>>i)&1 for i in range(24)]
            ceilings=[(weights[g[0][0]]+weights[g[0][1]])%2 for g in groups]
        else:
            weights=[h-min(node[1]) for h in node[1]]
            ceilings=[max(weights[i]+weights[j] for i,j in g) for g in groups]
        h,u=encode(weights,11),encode(ceilings,11)
        if tag in ("w","p"):
            theorem="integer_excludes" if tag=="w" else "parity_excludes"
            proof=f"{theorem} {board_name} {hex(q)} {h} {u} {inj} (by decide +kernel) (by decide +kernel)"
            return emit(q,proof,[])
        keep=[]; lost=[]
        for g,peak in zip(groups,ceilings):
            keep.append([(i,j) for i,j in g if weights[i]+weights[j]==peak])
            lost.extend((i,j) for i,j in g if weights[i]+weights[j]!=peak)
        next_mask=ban(lost,q)
        child=node_statement(node[2],keep,next_mask,marks,board_name,inj,emit)
        proof=(f"face_excludes {board_name} {hex(q)} {hex(next_mask)} {h} {u} {inj} "
               +f"(by decide +kernel) (by decide +kernel) (by decide +kernel) {child[0]}")
        return emit(q,proof,[child])
    if tag!="b":
        raise ValueError("Unexpected negative certificate")
    _,d,i,j,left,right=node
    others=[p for p in groups[d] if p!=(i,j)]
    yes_groups=groups.copy();yes_groups[d]=[(i,j)]
    no_groups=groups.copy();no_groups[d]=others
    yes_mask=ban(others,q);no_mask=ban([(i,j)],q)
    yes=node_statement(left,yes_groups,yes_mask,marks,board_name,inj,emit)
    no=node_statement(right,no_groups,no_mask,marks,board_name,inj,emit)
    proof=(f"split_excludes {board_name} {hex(q)} {hex(yes_mask)} {hex(no_mask)} "
           +f"⟨{d},by decide⟩ {marks[i]} (by decide +kernel) {yes[0]} {no[0]}")
    return emit(q,proof,[yes,no])


def integer_code(marks):
    return sum(1<<v for v in marks)


def join_blocks(body, refs, name):
    counter=0
    def walk(items):
        nonlocal counter
        if len(items)==1:return items[0]
        half=len(items)//2
        left=walk(items[:half]);right=walk(items[half:])
        counter+=1
        sym=f"{name}{counter}"
        if left[3]>=right[2]:
            raise ValueError("Codes must occupy disjoint increasing intervals")
        n=left[1]+right[1]
        body.extend([f"def {sym} : CodeBlock Exclusion.code {n} {hex(left[2])} {hex(right[3])} :=",
                     f"  CodeBlock.append {left[0]} {right[0]} (by decide +kernel)"])
        return sym,n,left[2],right[3]
    return walk(refs)


def entry(body,line,marks,b,inj,root):
    value=integer_code(marks);key=hex(value);name=f"one{line}"
    body.extend([f"def e{line} : Exclusion := makeExclusion {b} {key} {inj} (by decide +kernel) {root}",
                 f"def {name} : CodeBlock Exclusion.code 1 {key} {key} := CodeBlock.one _ e{line}"])
    return name,1,value,value


def simple_module(destination, items, index):
    name=f"S{index:04}"
    mod="Negative."+name
    body=[];refs=[]
    for line,marks,tree in items:
        b=f"b{line}";inj=f"inj{line}";term=f"neg{line}"
        board(body,b,marks,inj)
        def emit(q,reason,children):
            body.append(f"theorem {term} : ¬ Possible {b} {q} := {reason}")
            return term,mod
        node_statement(tree,root_groups(marks),0,marks,b,inj,emit)
        refs.append(entry(body,line,marks,b,inj,term))
    block=join_blocks(body,refs,"sub"+name)
    source(destination/"Negative"/(name+".lean"),["FixedRulerProof","SeparatedBlocks"],body)
    return block,mod


def hard_module(destination,line,marks,tree,chunk):
    name=f"H{line}"
    directory=destination/"Negative"/name
    package="Negative."+name+"."
    ns="Graceful15.FixedRuler.Generated."+name
    base=[]
    board(base,"board",marks,"inj")
    source(directory/"Base.lean",["FixedRulerProof","SeparatedBlocks"],base,ns)
    parts=[];deps=[];step=0
    def emit(q,reason,children):
        nonlocal step
        part=step//chunk
        mod=package+f"P{part:04}"
        if len(parts)<=part:
            parts.append([]);deps.append({package+"Base"})
        local=f"node{step}"
        parts[part].append(f"theorem {local} : ¬ Possible board {hex(q)} := {reason}")
        deps[part].update(m for _,m in children if m!=mod)
        step+=1
        return local,mod
    term,top=node_statement(tree,root_groups(marks),0,marks,"board","inj",emit)
    for i,body in enumerate(parts):
        source(directory/(f"P{i:04}.lean"),deps[i],body,ns)
    body=[]
    block=entry(body,line,marks,"board","inj",term)
    source(directory/"Root.lean",[top],body,ns)
    return (name+"."+block[0],*block[1:]),package+"Root"


def assemble(destination,items,name):
    body=[]
    block=join_blocks(body,[b for b,_ in items],"g"+name)
    body.extend([f"theorem result_{name} :",
                 f"    ∃ boards : Fin {block[1]} → Finset FormalSearch.Catalogue.Label, Function.Injective boards ∧",
                 "      ∀ i (G : SimpleGraph V24) [DecidableRel G.Adj] (f : V24 → FormalSearch.Catalogue.Label),",
                 "        Finset.univ.image f=boards i → ¬ Faithful G f :=",
                 f"  distinct_exclusions {block[0]}.get {block[0]}.uniqueCode",
                 f"#print axioms result_{name}"])
    source(destination/(name+".lean"),[m for _,m in items],body)


def generate(marks,certs,destination,group_size=24,cut=24):
    rows=sorted(((line,marks[line],proof) for line,proof in certs.items() if proof[0]!="g"),
                key=lambda row: integer_code(row[1]))
    chunks=[];all_items=[];simple_items=[]
    def flush():
        if chunks:
            it=simple_module(destination,chunks,len(simple_items))
            simple_items.append(it);all_items.append(it);chunks.clear()
    for line,m,t in rows:
        if t[0] in ("w","p"):
            chunks.append((line,m,t))
            if len(chunks)>=group_size:flush()
        else:
            flush()
            all_items.append(hard_module(destination,line,m,t,cut))
    flush()
    if simple_items:assemble(destination,simple_items,"NegativeDirect")
    if all_items:assemble(destination,all_items,"NegativeComplete")
    print("Negative declarations:",len(rows),"simple modules:",len(simple_items),
          "total source modules:",sum(1 for _ in destination.rglob("*.lean")),flush=True)
