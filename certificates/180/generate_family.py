"""Generate Lean certificates for a family of pairwise nonisomorphic extremal graphs."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
from gallery_blocks import code_blocks


def decode(marks, starts):
    if len(marks)!=24 or marks!=sorted(set(marks)) or marks[0]!=0 or marks[-1]!=180:
        raise ValueError("invalid 24-vertex label set")
    if len(starts)!=180:
        raise ValueError("the certificate must give one lower endpoint per distance")
    indices={value:i for i,value in enumerate(marks)}
    rows=[0]*24
    pairs=[]
    for distance,lower in enumerate(starts,1):
        a,b=indices[lower],indices[lower+distance]
        rows[a]|=1<<b;rows[b]|=1<<a
        pairs.append((a,b))
    if any(row.bit_count()!=15 for row in rows):
        raise ValueError("a vertex has a degree different from 15")
    twice=[sum((rows[i]&rows[j]).bit_count() for j in range(24) if rows[i]>>j&1)
           for i in range(24)]
    signature=sum(32**n for n in twice)
    return pairs,rows,signature


HEADER="""set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
"""


def lean_array(values):
    return "#["+ ",".join(map(str,values))+"]"

def packed(values, width):
    return hex(sum(n << (width*i) for i,n in enumerate(values)))


def make_group(items, group):
    name=f"Batch{group:04}"
    parts=["import ExtremalFamily",HEADER,"namespace Graceful15.Family."+name]
    names=[]
    for i,(line,marks,pairs,rows,sig) in enumerate(items):
        key=f"entry{i:03}"
        raw=f"data{i:03}"
        names.append(key)
        parts.extend([f"/- Pegg source line {line}. -/",f"private def {raw} : Table where",
                      f"  labels := {packed(marks,8)}",
                      f"  pairs := {packed((a+32*b for a,b in pairs),10)}",
                      f"  rows := {packed(rows,24)}",
                      *[f"private theorem {raw}_{op} : {op} {raw}=true := by decide +kernel"
                        for op in ("orderedCheck","pairCheck","rowsCheck","degreeCheck")],
                      f"private theorem {raw}_sig : measured {raw}={hex(sig)} := by decide +kernel",
                      f"def {key} : Entry := ⟨{hex(sig)}, checked {raw} _ {raw}_orderedCheck {raw}_pairCheck {raw}_rowsCheck {raw}_degreeCheck {raw}_sig⟩",""])
    parts.extend([f"def entries : Array Entry := {lean_array(names)}",
                  "end Graceful15.Family."+name,""])
    return name,"\n".join(parts)


def generate(records, destination, batch_size):
    out=destination/"Gallery"
    out.mkdir(parents=True,exist_ok=True)
    indexed={}
    for no,marks,starts in records:
        pairs,rows,sig=decode(marks,starts)
        if sig in indexed:
            raise ValueError("Two submitted graphs share a triangle-count multiset")
        indexed[sig]=(no,marks,pairs,rows,sig)
    entries=[indexed[sig] for sig in sorted(indexed)]
    modules=[]
    for index,start in enumerate(range(0,len(entries),batch_size)):
        name,source=make_group(entries[start:start+batch_size],index)
        modules.append(name)
        (out/(name+".lean")).write_bytes(source.encode())
    n=len(entries)
    if not n:raise ValueError("At least one graph is required")
    text=code_blocks(sorted(indexed),destination,batch_size,HEADER)
    (destination/"ExtremalGallery.lean").write_bytes(text.encode())
    print(f"Generated {len(modules)} groups containing {n} distinct signatures.",flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificates",type=Path)
    ap.add_argument("destination",type=Path)
    ap.add_argument("--batch-size",type=int,default=8)
    ap.add_argument("--limit",type=int)
    opt=ap.parse_args()
    if opt.batch_size<1:ap.error("Please use a positive batch size.")
    with gzip.open(opt.certificates,"rt",encoding="utf-8") as f:
        records=[json.loads(s) for s in f]
    generate(records[:opt.limit],opt.destination,opt.batch_size)
