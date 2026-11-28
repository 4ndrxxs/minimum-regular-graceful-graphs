"""Assemble a family of graph witnesses using disjoint intervals of triangle signatures."""


def code_blocks(signatures, destination, batch_size, header):
    sections = []
    for first in range(0,len(signatures),batch_size):
        group = first//batch_size
        leaves=[]
        body=[]
        for k,s in enumerate(signatures[first:first+batch_size]):
            e=f"Batch{group:04}.entry{k:03}"
            leaves.append((f"(CodeBlock.one Entry.value {e})",1,s,s))
        def append(refs):
            if len(refs)==1:
                return refs[0]
            middle=len(refs)//2
            a=append(refs[:middle]);b=append(refs[middle:])
            return (f"(CodeBlock.append {a[0]} {b[0]} (by decide +kernel))",
                    a[1]+b[1],a[2],b[3])
        got=append(leaves)
        name=f"B{group:04}"
        body.append(f"def {name} : CodeBlock Entry.value {got[1]} {hex(got[2])} {hex(got[3])} :=\n  {got[0]}")
        sections.append((name,got[1],got[2],got[3],body))
    # Sixteen small groups per module keep all numeric boundary checks shallow.
    modules=[];bodies=[]
    for start in range(0,len(sections),16):
        groups=sections[start:start+16]
        part=f"Order{start//16:02}"
        imports=["import SeparatedBlocks"]+[f"import Gallery.Batch{start+i:04}" for i in range(len(groups))]
        content=imports+[header,"namespace Graceful15.Family.Ordered"]
        for b in groups:content+=b[-1]
        content+=["end Graceful15.Family.Ordered",""]
        (destination/"Gallery"/(part+".lean")).write_bytes("\n".join(content).encode())
        modules.append(part)
    root=["import Gallery."+name for name in modules]+[header,"namespace Graceful15.Family"]
    seq=[("Ordered."+s[0],s[1],s[2],s[3]) for s in sections]
    def join(items):
        if len(items)==1:return items[0]
        i=len(items)//2
        a=join(items[:i]);b=join(items[i:])
        name=f"block{len(bodies):03}"
        n=a[1]+b[1]
        bodies.append(f"private def {name} : CodeBlock Entry.value {n} {hex(a[2])} {hex(b[3])} :=\n  CodeBlock.append {a[0]} {b[0]} (by decide +kernel)")
        return name,n,a[2],b[3]
    block=join(seq)
    root+=bodies+[f"theorem distinct_extremal_graphs :\n    ∃ (graphs : Fin {len(signatures)} → SimpleGraph V24) (decs : ∀ i, DecidableRel (graphs i).Adj)\n      (f : Fin {len(signatures)} → V24 → Fin 181), (∀ i, @Faithful (graphs i) (decs i) (f i)) ∧\n      ∀ i j, i≠j → IsEmpty (graphs i ≃g graphs j) :=\n  mutually_distinct {block[0]}.get {block[0]}.uniqueCode",
                 "#print axioms distinct_extremal_graphs","end Graceful15.Family",""]
    return "\n".join(root)
