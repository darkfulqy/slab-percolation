"""Exact finite checks for the nonlinear column penalty in the transfer lemma.
Take q=2 or 3. The exponent is scaled by q * (#marked sites)^2,
so both the spin norm and its conditional expectation give *integer* powers.
We also check stochastic transfer from two free tiles to the entire graph.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

def norm2(q,colours):
    return q*sum(colours.count(c)**2 for c in range(q))-len(colours)**2
def evaluate(q,v,s,tiles,edges):
    nodes=max(max(t) for t in tiles)+1
    z=0;E=F(0);W=F(0);checks=0
    for m in range(1<<len(edges)):
        part=list(range(nodes))
        for j,(a,b) in enumerate(edges):
            if m>>j&1:
                x,y=part[a],part[b];part=[y if i==x else i for i in part]
        ids=list(set(part))
        d=[ids.index(i) for i in part]
        n=len(ids)
        k=sum(sum(d[a]==d[b] for a in t for b in t) for t in tiles)
        target=(q-1)*k
        z+=v**m.bit_count()*q**n
        # Jensen conditional on open edges.
        h=0;cmp=F(0)
        for colour in product(range(q),repeat=n):
            x=sum(norm2(q,[colour[d[j]] for j in t]) for t in tiles)
            h+=x;cmp+=s**x
        assert h==q**n*target
        assert q**n*s**target<=cmp
        E+=v**m.bit_count()*q**n*s**target
        W+=v**m.bit_count()*cmp
        checks+=q**n
    # independently sum the unconditional spin moment by the Gibbs weights.
    independent=sum((v+1)**sum(c[a]==c[b] for a,b in edges)*s**sum(norm2(q,[c[j] for j in t]) for t in tiles) for c in product(range(q),repeat=nodes))
    assert W==independent
    return E/z,W/z,checks
def go():
    out=[]
    for q,v,s in product([2,3],[1,3],[F(1,2),F(5,6)]):
        cols=[(0,1,2),(3,4,5)]
        vert=[(0,1),(1,2)]; extra=[(i,i+3) for i in range(3)]
        small,smallspin,cnt=evaluate(q,v,s,[cols[0]],vert)
        bulk,bulkspin,cnt2=evaluate(q,v,s,cols,vert+[(a+3,b+3) for a,b in vert]+extra)
        assert bulk<=small**2<=smallspin**2
        out.append(dict(q=q,v=v,penalty_base=str(s),states=cnt+cnt2,slack=str(small**2-bulk),spin_Jensen_slack=str(bulkspin-bulk)))
    print('quadratic tests',len(out),'joint states',sum(t['states'] for t in out),'failures 0')
    Path(__file__).with_name('quadratic_results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__': go()
