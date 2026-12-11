"""Exact finite operations for the radial criterion. Python 3.10+, stdlib.

level(n) streams (row, lower entries, upper entries, linear forms). Its
running time is prohibitive except at n=1. The mathematical prescription
is for arbitrary n. Do not interpret a truncated list of rows as a test.
"""
from collections import Counter
from fractions import Fraction as F
from heapq import heappush, heappop
from itertools import combinations, combinations_with_replacement, product
from math import ceil, prod

A = 2 * 9**3


def infnorm(x):
    return max(map(abs, x))


def diff(x, y):
    return x[0]-y[0], x[1]-y[1]


def dot(q, x):
    return q[0]*x[0]+q[1]*x[1]


def directions(n):
    return tuple((F(i,n),F(j,n)) for i,j in product(range(-n,n+1),repeat=2)
                 if max(abs(i),abs(j)) == n)


def moment2(row):
    """row consists of distinct sorted (time, probability) pairs."""
    total, tail = F(0), F(1)
    for x, p in row:
        total += x*x*(tail**4-(tail-p)**4)
        tail -= p
    if tail:
        raise ValueError("probabilities do not sum to 1")
    return total


def rows(n):
    den = n**8
    for word in combinations_with_replacement(range(n**5+1),den):
        row = tuple((F(i,n),F(k,den)) for i,k in Counter(word).items())
        if moment2(row) <= 1:
            yield row


def quantize(row, n):
    """Lemma 2.1 for a finite input with rational atoms and probabilities."""
    probs = Counter()
    for x,p in row:
        probs[min(n**5, int(n*x))] += p
    exact = rounded = F(0)
    out = []
    for i in sorted(probs):
        exact += probs[i]
        next_cdf = F(ceil(exact*n**8),n**8)
        if next_cdf > rounded:
            out.append((F(i,n), next_cdf-rounded))
        rounded = next_cdf
    return tuple(out)


def graph(lo, hi):
    return tuple(((i,j), (i+di,j+dj))
                 for i,j in product(range(lo,hi+1),repeat=2)
                 for di,dj in ((1,0),(0,1)) if i+di<=hi and j+dj<=hi)


def samples(row, edges):
    for letters in product(row,repeat=len(edges)):
        adj = {}
        for (x,y),(t,_) in zip(edges,letters):
            adj.setdefault(x,[]).append((y,t))
            adj.setdefault(y,[]).append((x,t))
        yield prod(p for _,p in letters), adj


def paths(adj, root):
    dist = {root:F(0)}
    heap = [(F(0),root)]
    while heap:
        d,x = heappop(heap)
        if dist[x] != d:
            continue
        for y,t in adj[x]:
            if y not in dist or d+t < dist[y]:
                dist[y] = d+t
                heappush(heap, (d+t,y))
    return dist


def expected_times(row,b):
    result = Counter()
    for p,adj in samples(row,graph(-b,b)):
        for z,d in paths(adj,(0,0)).items():
            result[z] += p*d
    return result


def bad_probability(row,q,delta,H,side):
    R = H*side
    edges = graph(-R,side-1+R)
    total = F(0)
    for p,adj in samples(row,edges):
        for x in product(range(side),repeat=2):
            if any(infnorm(diff(y,x)) == R and d <= dot(q,diff(y,x))+delta*R
                   for y,d in paths(adj,x).items()):
                total += p
                break
    return total


def threshold(q,delta,H):
    a = sum(map(abs,q))
    if H*delta < 4*a:
        raise ValueError("insufficient separation")
    D = (2*H+3)**2
    theta = F(delta)/(2*(a+delta))
    return F(1,(4*D)**ceil(D/theta))


def candidates(n):
    """Omit q=0 (admitted automatically)."""
    for j in range(1,n+1):
        delta = F(1,j)
        for H in range(1,n+1):
            bnd = min(F(A),H*delta/4)
            coords = sorted({F(num,den) for den in range(1,n+1)
                             for num in range(-int(bnd*den),int(bnd*den)+1)})
            for q in product(coords, repeat=2):
                if not 0 < sum(map(abs,q)) <= bnd:
                    continue
                for side in range(1,n//H+1):
                    yield (q,delta,H,side)


def entries(n,row):
    V = directions(n)
    lower = [F(0)]*len(V)
    upper = [F(A)]*len(V)
    for q,delta,H,side in candidates(n):
        if bad_probability(row,q,delta,H,side) < threshold(q,delta,H):
            lower = [max(x,dot(q,v)) for x,v in zip(lower,V)]
    for b in range(3,n+1):
        penalty = F((1+2*A)*4*b*(2*b+1),n)
        for z,cost in expected_times(row,b).items():
            j = infnorm(z)
            if not 1<=j<=b-2:
                continue
            u = (F(z[0],j), F(z[1],j))
            upper = [min(x,cost/j+penalty+A*infnorm(diff(v,u)))
                     for x,v in zip(upper,V)]
    return tuple(lower),tuple(upper)


def forms(n,low,high):
    """Sparse signed vertices in equation (5.1), given as (index, weight) tuples."""
    slopes = [(i,1,F(u)) for i,u in enumerate(high)]
    slopes += [(i,-1,-F(l)) for i,l in enumerate(low)]
    yield ()
    for i,sign,c in slopes:
        m = F(n) if c*n <= 1 else 1/c
        yield ((i,sign*m),)
    for (i,si,ci),(j,sj,cj) in combinations(slopes,2):
        if ci==cj:
            continue
        x = (1-cj*n)/(ci-cj)
        y = n-x
        if x>0 and y>0:
            if i==j:
                yield ((i,si*x+sj*y),)
            else:
                yield ((i,si*x),(j,sj*y))


def evaluate(Fset, gauge):
    return max(sum((c*gauge[i] for i,c in z),F(0)) for z in Fset)


def level(n):
    if n < 1:
        raise ValueError("n must be positive")
    for row in rows(n):
        L,U = entries(n,row)
        yield row,L,U,tuple(forms(n,L,U))


def test_value(n, gauge):
    values = tuple(gauge(v) for v in directions(n))
    return min(evaluate(terms,values) for _,_,_,terms in level(n))


if __name__ == "__main__":
    print("Level 1, unit diamond:",test_value(1,lambda v: abs(v[0])+abs(v[1])))
    print("Level 1, unit square:",test_value(1,infnorm))
