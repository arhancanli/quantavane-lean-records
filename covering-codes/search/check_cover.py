# check_cover.py: independent check of a binary code file (one word per line, character j = coordinate j).
# Covering radius by breadth-first dilation over all of F_2^n (cov_t = words within distance t of the code), n <= 26.
# usage: python3 check_cover.py FILE R  -> 'PASS' when the M words are distinct and the covering radius is exactly R.
import sys, numpy as np
W=[l.strip() for l in open(sys.argv[1]) if l.strip()]; R=int(sys.argv[2]); n=len(W[0])
assert all(len(w)==n and set(w)<={'0','1'} for w in W) and n<=26
C=np.array(sorted({int(w[::-1],2) for w in W}),dtype=np.int64)
idx=np.arange(1<<n,dtype=np.int64); cov=np.zeros(1<<n,bool); cov[C]=True; t=0
while not cov.all():
    new=cov.copy()
    for j in range(n): new|=cov[idx^(1<<j)]
    cov=new; t+=1
ok=len(C)==len(W) and t==R
print(('PASS' if ok else 'FAIL'),'n',n,'M',len(W),'distinct',len(C),'radius',t,'claimed',R)
sys.exit(0 if ok else 1)
