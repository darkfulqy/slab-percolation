"""Exact, independent check of the finite-volume two-field pressure comparison.
The graph is a width-two vertical strip with an arbitrary edge set. This does
not use a thermodynamic extrapolation. It checks the inequality before logs,
the Edwards-Sokal mapping, and the orientation of the comparison.
"""
from fractions import Fraction
from collections import Counter
from itertools import product
from pathlib import Path
import json
def fk(n,ed,plus,minus,top,bot):
    ans=Counter()
    for m in range(1<<len(ed)):
        rep=list(range(n))
        for bit,(u,v) in enumerate(ed):
            if (m>>bit)&1:
                a,b=rep[u],rep[v]
                if a!=b:rep=[b if i==a else i for i in rep]
        iscut=not ({rep[x] for x in top}&{rep[x] for x in bot})
        sizes=tuple(sorted((sum(rep[u]==i for u in plus),sum(rep[u]==i for u in minus)) for i in set(rep)))
        ans[m.bit_count(),iscut,sizes]+=1
    return ans
def calcfk(a,q,v,h):
    z=d=m=mc=0
    for (k,dis,sizes),cnt in a.items():
        w=cnt*v**k
        z+=w*q**len(sizes)
        d+=dis*w*q**len(sizes)
        for x,y in sizes:w*=h**x+h**y+q-2
        m+=w;mc+=dis*w
    return z,d,m,mc
def spins(n,ed,plus,minus,q,v,h):
    return sum((1+v)**sum(x[i]==x[j] for i,j in ed)*h**(sum(x[u]==0 for u in plus)+sum(x[u]==1 for u in minus)) for x in product(range(q),repeat=n))
def go():
    n=10
    base=[(i,i+1) for i in range(0,n,2)]+[(i,i+2) for i in range(n-2)]
    top=(6,7);bot=(2,3)
    plus=(8,9);minus=(0,1)
    graphs=[base,base+[(1,2),(7,8)],base[1:-1],base+[(2,5),(5,6)],base+[(0,3),(3,6),(6,9)]]
    tests=ct=0
    for ed in graphs:
        a=fk(n,ed,plus,minus,top,bot)
        outer=[(i,j) for i,j in ed if i in minus and j in minus]
        upper=[(i-8,j-8) for i,j in ed if i in plus and j in plus]
        for q,v,h in product((2,3,4,5,7),(1,2,5),(1,2,3,9)):
            z,d,m,mc=calcfk(a,q,v,h)
            ratio=Fraction(1)
            for sub in (outer,upper):
                ratio*=Fraction(spins(2,sub,(0,1),(),q,v,h),spins(2,sub,(0,1),(),q,v,1))
            # stronger than inequality without conditioning
            if not (m>=mc>=d*ratio and z>=d):raise AssertionError((ed,q,v,h,z,d,m,mc,ratio))
            if q in (2,3) and v==2 and h in (1,3):
                if m!=spins(n,ed,plus,minus,q,v,h):raise AssertionError('cluster colouring')
                ct+=1
            tests+=1
    out=dict(graphs=len(graphs),weighted_tests=tests,colouring_cross_checks=ct,configurations=sum(2**len(ed) for ed in graphs),failures=0)
    Path(__file__).with_name('slab_results.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':go()
