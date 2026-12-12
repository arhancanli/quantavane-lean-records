# Independent check (reads D and S from the .lean text only): the lines D+j (mod N) form a projective plane
# (every pair of distinct points on exactly one line, every line q+1 points) and 1 <= |S cap line| <= C. D4 step 42.
import re, sys, itertools
t=open(sys.argv[1]).read(); C=int(sys.argv[2])
D=[int(x) for x in re.search(r'def D : List Nat := \[(.*?)\]',t).group(1).split(',')]
S=set(int(x) for x in re.search(r'def S : List Nat := \[(.*?)\]',t).group(1).split(','))
N=int(re.search(r'abbrev Pt := Fin (\d+)',t).group(1)); q=len(D)-1
assert N==q*q+q+1 and len(set(d%N for d in D))==q+1
cnt={}
for j in range(N):
    L=sorted((d+j)%N for d in D)
    for a,b in itertools.combinations(L,2): cnt[(a,b)]=cnt.get((a,b),0)+1
pairs_ok=len(cnt)==N*(N-1)//2 and set(cnt.values())=={1}
loads=[len(S & {(d+j)%N for d in D}) for j in range(N)]
ok=pairs_ok and min(loads)>=1 and max(loads)<=C
print('RESULT %s q=%d N=%d |S|=%d pairs_once=%s loads min=%d max=%d (C=%d)'%('PASS' if ok else 'FAIL',q,N,len(S),pairs_ok,min(loads),max(loads),C))
