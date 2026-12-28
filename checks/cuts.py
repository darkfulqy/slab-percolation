"""Exhaust all vertex bipartitions that could define a minimal bond cut.
Connectedness of modular cut components is checked directly on grids.
"""
import itertools, json
from pathlib import Path

def inspect(shape):
    d=len(shape)
    x=list(itertools.product(*[range(i) for i in shape]))
    n=len(x)
    rows=[0]*n
    from collections import defaultdict
    squares=defaultdict(set)
    edges=[]
    for i,u in enumerate(x):
        for j in range(d):
            v=list(u);v[j]+=1
            if v[j]>=shape[j]:continue
            k=x.index(tuple(v))
            for offset in range(d):
                if offset==j:continue
                for a in [0,-1]:
                    z=list(u);z[offset]+=a
                    if 0<=z[offset]<shape[offset]-1:squares[tuple(z),tuple(sorted([j,offset]))].add(len(edges))
            rows[k]|=1<<i;rows[i]|=1<<k;edges.append((i,k))
    ar=[0]*len(edges)
    for vals in squares.values():
        assert len(vals)==4
        for t in vals:ar[t]|=sum(1<<e for e in vals)
    def conn(state,nb):
        seen=0;left=state&-state
        while left:
            v=left&-left
            seen|=v
            left=(left|nb[v.bit_length()-1])&state&~seen
        return seen==state
    num=0;crossings=0
    faces=[sum(1<<i for i,u in enumerate(x) if u[-1]==z) for z in (0,shape[-1]-1)]
    for a in range(1,(1<<n)-1,2):
        b=((1<<n)-1)^a
        if not conn(a,rows) or not conn(b,rows):continue
        f=[e for e,(i,j) in enumerate(edges) if ((a>>i)^(a>>j))&1]
        assert conn(sum(1<<e for e in f),ar)
        num+=1
        if not (faces[0]&b or faces[1]&a):
            assert len(f)>=n//shape[-1]
            crossings+=1
        pts=[x[v] for e in f for v in edges[e]]
        box=[(min(vals),max(vals)) for vals in zip(*pts)]
        assert max(hi-lo for lo,hi in box)<=len(f)
        if all(hi-lo<shape[i]-1 for i,(lo,hi) in enumerate(box)):
            outside=sum(1<<i for i,y in enumerate(x) if any(not (lo<=z<=hi) for (lo,hi),z in zip(box,y)))
            assert conn(outside,rows)
            assert not (outside&a and outside&b)
    return dict(shape=shape,minimal_cuts=num,face_cuts=crossings,failures=0)
if __name__=='__main__':
    out=[inspect(s) for s in [(3,3),(4,4),(2,2,2),(3,3,2),(2,2,2,2)]]
    print(out)
    Path(__file__).with_name('cut_results.json').write_text(json.dumps(out,indent=2)+'\n')
