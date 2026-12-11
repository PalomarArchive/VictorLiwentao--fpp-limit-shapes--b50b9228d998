"""Exact checks for the radial criterion. No external dependencies."""
from itertools import product, combinations
from fractions import Fraction as F
from math import prod
from radial import (level, A, directions, test_value, forms, evaluate, quantize,
                    moment2, diff, infnorm, graph, expected_times, bad_probability,
                    threshold, candidates)


def check_level():
    whole = list(level(1))
    assert len(whole)==2
    for law,L,U,columns in whole:
        assert len(L)==len(U)==8 and min(U)==max(U)==A
        assert min(L)==max(L)==0
        assert max(map(len,columns))<=2
    assert test_value(1,infnorm)==F(1,A)
    assert test_value(1,lambda x: abs(x[0])+abs(x[1]))==F(2,A)
    assert all(len(directions(n))==8*n for n in range(1,33))
    assert len(list(candidates(1)))==0
    print("Full first level: 2 laws, 8 directions. Square 1/1458, diamond 1/729.")


def primal(n,L,U,g):
    # Solve in the scale coordinate by enumerating line intersections.
    # Entry (a,b) represents a*c+b before adding c and multiplying the error by n.
    lines = [(F(0),F(0))]
    for l,u,x in zip(L,U,g):
        lines.extend([(l,-x),(-u,x)])
    scales = {F(0)}
    for (a,b),(r,s) in combinations(lines,2):
        if r!=a:
            c = F(s-b)/(a-r)
            if c>=0:
                scales.add(c)
    return min(c+n*max(a*c+b for a,b in lines) for c in scales)


def check_dual():
    domain = [F(0),F(1,3),F(1),F(2)]
    intervals = [(a,b) for a in domain for b in domain if a<=b]
    count=0
    for n,rows in product((1,2,7),product(intervals,repeat=2)):
        L,U=zip(*rows)
        cols = list(forms(n,L,U))
        for g in product((F(1,5),F(1),F(3,2)),repeat=2):
            assert primal(n,L,U,g)==evaluate(cols,g)
            count+=1
    assert count==2700
    print("Exact primal/dual agreement in 2700 interval problems, including zero widths.")


def check_walks():
    # Test all 8-step nearest-neighbor paths. Retain actual marked pieces
    # and compare gaps, using side 2 and displacement 2.
    count=0
    for steps in product([(0,1),(0,-1),(1,0),(-1,0)],repeat=8):
        marks=[(0,0)]
        x=(0,0)
        for a,b in steps:
            x=(x[0]+a,x[1]+b)
            if infnorm(diff(x,marks[-1]))==2:
                marks.append(x)
        cells=[(a//2,b//2) for a,b in marks]
        last={cell:i for i,cell in enumerate(cells)}
        j=last[cells[0]]
        used=set()
        total=(0,0)
        while j<len(marks)-1:
            assert cells[j] not in used
            used.add(cells[j])
            d=diff(marks[j+1],marks[j])
            next_j=last[cells[j+1]]
            assert next_j>j and infnorm(diff(cells[next_j],cells[j]))<=2
            assert infnorm(diff(marks[next_j],marks[j+1]))<2
            total=(total[0]+d[0],total[1]+d[1])
            j=next_j
        assert cells[-1] not in used and infnorm(diff(x,total))<=(len(used)+1)*2+2
        count+=1
    print(f"Last visits and displacement bound: all {count} eight-step paths passed.")


def check_block():
    # H=l=1, delta=1 and q=(1/4,0). A bad cell is equivalent to at least
    # one incident zero. Other edges have weight 2. This also tests ties.
    assert len(graph(-1,1))==12
    q=(F(1,4),F(0))
    beta=threshold(q,F(1),1)
    assert beta==F(1,100**63)
    for p in (F(1,2),F(1,2**500)):
        row=((F(0),p),(F(2),1-p))
        bad=bad_probability(row,q,F(1),1,1)
        assert bad==1-(1-p)**4
        assert (bad<beta)==(p<F(1,2))
    print("Two lower-certificate probabilities matched 1-(1-p)^4 on 4096 configurations each.")
    # A genuine certificate within the normalized class: R=1, H=1,
    # delta=1/2, q=(1/8,0), upper edge weight 1. Short costs are zeros.
    q=(F(1,8),F(0))
    p=F(1,2**500)
    row=((F(0),p),(F(1),1-p))
    assert moment2(row)<=1
    assert bad_probability(row,q,F(1,2),1,1)==1-(1-p)**4<threshold(q,F(1,2),1)
    assert all(cost==abs(z[0])+abs(z[1])
               for z,cost in expected_times(((F(1),F(1)),),3).items())
    print("Normalized nonconstant 0/1 law: q=(1/8,0) certified. Constant unit-time box passed.")


def common_uniform_bad(row,pi,n):
    def cuts(law):
        start=F(0)
        for x,p in law:
            yield start,start+p,x
            start+=p
    bad=F(0)
    for a,b,x in cuts(row):
        for c,d,y in cuts(pi):
            length=min(b,d)-max(a,c)
            if length>0:
                assert y<=x
                if x-y>F(1,n):
                    bad+=length
    return bad


def check_discretization():
    rows=[
        ((F(0),F(1,3)),(F(3,7),F(1,3)),(F(2),F(1,3))),
        ((F(1,2),1-F(1,10**6)),(F(10**9),F(1,10**6))),
        ((F(0),F(1,2)),(F(1),F(1,2))),
        ((F(0),F(1)),)
    ]
    for n,row in product(range(1,41),rows):
        Y2=sum(prod(p for _,p in items)*min(x for x,_ in items)**2
               for items in product(row,repeat=4))
        assert Y2==moment2(row)<=1
        pi=quantize(row,n)
        assert moment2(pi)<=Y2
        assert all((x*n).denominator==1 and x<=n**4 and
                   (p*n**8).denominator==1 for x,p in pi)
        assert common_uniform_bad(row,pi,n)<=F(2,n*n)
    print("One-sided rounding: 160 exact coupling checks, including a rare large atom.")


def check_two_point():
    costs=[min(a+b,c+d) for a,b,c,d in product((0,1),repeat=4)]
    assert F(sum(costs),16)==F(5,8)
    e=F(1,1024)
    assert 3*e/8 < F(1,2048)
    assert F(12,2048)+F(3,4096)<F(1,100)<F(1,32)
    assert 1+e<2 and 2+5*e/8<2*(1+3*e/8)
    print("Two-point example: 16 square assignments, mean 5/8 and strict comparison passed.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_level()
    check_dual()
    check_walks()
    check_block()
    check_discretization()
    check_two_point()
    print("Only level 1 was generated in full. The general results use the written arguments.")
