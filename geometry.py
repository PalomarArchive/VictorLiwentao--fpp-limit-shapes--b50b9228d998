"""Exact arithmetic checks for sections 6 through 9. No simulation or external dependencies."""
from fractions import Fraction as F
from itertools import product
from collections import Counter


def unit(n):
    return F(1, 2**n)


def three_directions():
    # Section 8.3. The Peierls bound is sum_{m>=4} 4*m*x^m.
    x = F(4,16)
    bound = 4*x**4*(4-3*x)/(1-x)**2
    assert x*x == 16*unit(8) and bound < 1
    print(f"Oriented circuit sum at p=1-2^-8: {bound} < 1.")
    m = 2**20
    P, Q, r = 1-unit(9), 1-unit(60), 1-unit(30)
    assert 1-unit(8) < P < Q < 1
    assert 1-(1-r)**2 == Q
    assert 1-m*(1-r) == 1-unit(10) > P  # Bernoulli's inequality
    # Lattice points have t=x+y. Both coarse steps have t-increment m.
    assert (m-1)+1 == m and F((m-1)-1,m) == 1-F(2,m)
    print("Two-flag comparison: high opening probability and near-axis slope passed.")
    # The string entropy contribution uses log(2) < 1 and log(1+x) <= x.
    for q,eta,power,coefficient in [(1-Q,0,72,75),(1-P,F(1,m),20,43)]:
        delta = unit(power)
        assert delta <= q/2
        upper=(eta+delta)*power+3*delta
        assert upper == coefficient*delta < q/8
    print("Both path entropy bounds lie strictly below their Chernoff exponents.")
    lower_t,upper_t,H = unit(80),F(1,4),unit(108)
    noise = unit(112)
    assert 1+upper_t+H+noise < 2
    # Each column is (small face upper bound, target min, target max, large face lower bound).
    faces = (
        (lower_t+H,unit(78),unit(76),unit(72)*upper_t),
        (H,unit(106),unit(102),unit(20)*lower_t),
        (F(0),unit(110),unit(109),H),
    )
    for a,b,c,d in faces:
        assert a+2*noise < b < c < d-2*noise
    print("Three-direction box: all six strict face margins survive smoothing.")


def check_maximal_coupling():
    count=0
    laws=[tuple(F(i,8) for i in p) for p in product(range(1,9), repeat=3) if sum(p)==8]
    for p,q in product(laws,repeat=2):
        common=[min(a,b) for a,b in zip(p,q)]
        tv=1-sum(common)
        joint=[[F(0) for _ in p] for _ in p]
        for i,j in product(range(3),repeat=2):
            if tv:
                joint[i][j]=(p[i]-common[i])*(q[j]-common[j])/tv
            if i==j:
                joint[i][j]+=common[i]
        assert tuple(map(sum,joint))==p and tuple(map(sum,zip(*joint)))==q
        for i in range(3):
            assert 1-joint[i][i]/p[i]==max(0,p[i]-q[i])/p[i] <= sum(abs(a-b) for a,b in zip(p,q))/min(p)
        count+=1
    print(f"Maximal coupling and conditional change bound: {count} pairs of three-label laws.")


def check_coarse_paths():
    for m in range(3,18):
        uses=Counter()
        # Translation of fixed paths with step vectors (m,0) and (m-1,1).
        for i,j in product(range(-4,5), repeat=2):
            for rise in (0,1):
                a,b=i*m+j*(m-1),j
                for d in range(m):
                    x,y=(a,b+1) if d==m-1 and rise else (a+1,b)
                    assert (a+b)%m==d
                    uses[(a,b,x,y)]+=1
                    a,b=x,y
                assert (a,b)==(i*m+j*(m-1)+m-rise,j+rise)
        assert max(uses.values())==2
    print("Coarse paths: at most two uses of a fine edge on 15 test grids.")


def check_margins():
    # General parameter reservations from the sharp-dimension proof.
    for k in range(1,33):
        budget=F(1,4)
        levels=[]
        for i in range(1,k):
            c,d=F(i,k),F(1,i+1)
            u=budget/2
            l=c*u/8
            budget=min(c*u/8,d*l/4)
            levels.append((l,u,c,d))
        tail=budget/2
        for l,u,c,d in reversed(levels):
            assert l+tail < c*u and tail < d*l
            tail+=u
        assert 0<tail<F(1,4)
    assert (F(1,128)+F(1,128))*2/F(1,2)==F(1,16)<1
    assert F(5,4)-F(1,64)>1 and F(7,4)+F(1,64)<2
    print("32 synthetic interval constructions and contraction constants passed.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    three_directions()
    check_maximal_coupling()
    check_coarse_paths()
    check_margins()
    print("These checks cover finite steps. No limiting FPP profile was inferred numerically.")
