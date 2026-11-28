"""Prove a complete oriented and reflection-normalized label-set count in Lean."""
from collections import defaultdict
import json
from pathlib import Path
import re
import sys
from contract_domains import root_groups
from generate_family import decode
from negative_sources import encode, board, OPTIONS


def save(path, imports, lines):
    path.parent.mkdir(parents=True, exist_ok=True)
    s="\n".join("import "+x for x in sorted(set(imports)))+"\n"+OPTIONS
    s+="\nnamespace Graceful15.LabelSets.Enumeration\nopen Graceful15.Family Graceful15.FixedRuler\n"
    s+="\n".join(lines)+"\nend Graceful15.LabelSets.Enumeration\n"
    path.write_bytes(s.encode("utf-8"))


def number(marks):
    return sum(1<<x for x in marks)


def bit(x):
    return "true" if x else "false"


def make_data(stage, name, items, out):
    lines=[];imports={"LabelUniverse"}
    for line, m, proof, dependency, ns in items:
        yes=proof[0]=="g"
        val=number(m)
        other=number([180-x for x in m])
        if val==other:raise ValueError("Self-reflected ruler")
        parent=f"c{line}"; mirror=f"m{line}"
        if yes:
            b=f"b{line}";inj=f"i{line}"
            board(lines,b,m,inj)
            pairs,rows,_=decode(m,proof[1])
            p=encode((i+32*j for i,j in pairs),10)
            r=encode(rows,24)
            lines.append(f"def {parent} : Outcome true := positive {b} {p} {r} {hex(val)} {inj} "
                         +"(by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        else:
            imports.add(dependency)
            b=ns+("board" if ".H" in ns else f"b{line}")
            inj=ns+("inj" if ".H" in ns else f"inj{line}")
            first=[g[0] for g in root_groups(m)]
            p=encode((i+32*j for i,j in first),10)
            lines.append(f"def {parent} : Outcome false := negative {ns}e{line} {p} {inj} (by decide +kernel)")
        lines.append(f"private theorem {mirror} : markCode (reflected {parent}.marks)={hex(other)} := "
                     +f"(reverseCode_spec {b} {inj}).symm.trans (by decide +kernel)")
        lines.append(f"def r{line} : Outcome {bit(yes)} := flip {parent} {hex(other)} {mirror}")
        for key,smaller,sym,reason in [
            (val,val<other,f"a{line}",f"putOnSide {parent} {hex(other)} {mirror}"),
            (other,other<val,f"z{line}",f"putOnSide r{line} {hex(val)} (flip_back {parent} _ {mirror})")]:
            lines.append(f"def {sym} : Ranked {bit(yes)} {bit(smaller)} := {reason} {bit(smaller)} (by decide +kernel)")
            out[yes,smaller].append((key,sym,"Classified."+name))
    save(stage/"Classified"/(name+".lean"),imports,lines)


def compact(parts):
    if len(parts)==1:return parts[0]
    cut=len(parts)//2
    l=compact(parts[:cut]);r=compact(parts[cut:])
    return f"(CodeBlock.append {l} {r} (by decide +kernel))"


def ordered_modules(stage, rows, truth, smaller):
    kind=("Y" if truth else "N")+("S" if smaller else "L")
    key=f"(@Ranked.key {bit(truth)} {bit(smaller)})"
    found=sorted(rows)
    if len({v for v,_,_ in found})!=len(found):raise ValueError("Repeated code")
    blocks=[]
    for start in range(0,len(found),96):
        group=found[start:start+96]
        name=f"Sort{kind}{start//96:04}"
        body=[];leaves=[]
        for offset in range(0,len(group),12):
            small=group[offset:offset+12]
            sym=f"s{name}_{offset//12}"
            term=compact(["(CodeBlock.one "+key+" "+x[1]+")" for x in small])
            body.append(f"private def {sym} : CodeBlock {key} {len(small)} {hex(small[0][0])} {hex(small[-1][0])} := {term}")
            leaves.append(sym)
        sym="k"+name
        body.append(f"def {sym} : CodeBlock {key} {len(group)} {hex(group[0][0])} {hex(group[-1][0])} := {compact(leaves)}")
        save(stage/"Classified"/(name+".lean"),[e[2] for e in group],body)
        blocks.append((sym,"Classified."+name,len(group),group[0][0],group[-1][0]))
    imports=[s[1] for s in blocks];lines=[]
    def join(parts):
        if len(parts)==1:return parts[0]
        mid=len(parts)//2;a=join(parts[:mid]);b=join(parts[mid:])
        n=a[2]+b[2];sym=f"joined{kind}{len(lines)}"
        lines.append(f"private def {sym} : CodeBlock {key} {n} {hex(a[3])} {hex(b[4])} := "
                     +f"CodeBlock.append {a[0]} {b[0]} (by decide +kernel)")
        return sym,None,n,a[3],b[4]
    root=join(blocks)
    lines.append(f"def family{kind} := {root[0]}")
    save(stage/"Classified"/("All"+kind+".lean"),imports,lines)
    return root[2]


def generate(stage,marks,proofs):
    index={}
    for path in (stage/"Negative").rglob("*.lean"):
        data=path.read_text(encoding="utf-8")
        mod=".".join(path.relative_to(stage).with_suffix("").parts)
        hard=next((x for x in path.parts if re.fullmatch("H[0-9]+",x)),None)
        ns="Graceful15.FixedRuler.Generated."+(hard+"." if hard else "")
        for s in re.findall(r"^def e(\d+) : Exclusion",data,flags=re.M):
            index[int(s)]=(mod,ns)
    neg=defaultdict(list);pos=[];families=defaultdict(list)
    for i,t in proofs.items():
        if t[0]=="g":pos.append((i,marks[i],t,None,None))
        else:
            mod,ns=index[i]
            neg[mod].append((i,marks[i],t,mod,ns))
    for n,records in enumerate(neg.values()):make_data(stage,f"N{n:04}",records,families)
    for start in range(0,len(pos),20):make_data(stage,f"Y{start//20:04}",pos[start:start+20],families)
    numbers={case:ordered_modules(stage,rows,*case) for case,rows in families.items()}
    p,n=numbers[True,True],numbers[False,True]
    if (p,n)!=(numbers[True,False],numbers[False,False]):raise ValueError("Unbalanced reflections")
    lines=[f"theorem exact_label_set_classification (published : rulers.card={2*p+2*n}) :",
           f"    supporting.card={2*p} ∧ canonicalSupporting.card={p} :=",
           "  classify familyYS.get familyYL.get familyNS.get familyNL.get",
           "    familyYS.uniqueCode familyYL.uniqueCode familyNS.uniqueCode familyNL.uniqueCode published",
           "#print axioms exact_label_set_classification"]
    save(stage/"LabelClassification.lean",["Classified.All"+s for s in ["YS","YL","NS","NL"]],lines)
    print("Formalized target, oriented and up to reflection:",p*2,p,
          "excluded orientations:",n*2,"source modules:",sum(1 for _ in (stage/"Classified").rglob("*.lean"))+1,flush=True)
