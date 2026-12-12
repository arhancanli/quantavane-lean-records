# check_cover.py: independent check of a binary code file (one word per line, character j = coordinate j).
# Exact Hamming distance from every word of F_2^n to the code by one relaxation pass per coordinate (n <= 28).
# usage: python3 check_cover.py FILE R  -> prints 'PASS n M R' when the M words are distinct and the covering radius is exactly R.
import sys, numpy as np
W=[l.strip() for l in open(sys.argv[1]) if l.strip()]; R=int(sys.argv[2]); n=len(W[0])
assert all(len(w)==n and set(w)<={'0','1'} for w in W) and n<=28
C=sorted({int(w[::-1],2) for w in W})
d=np.full(1<<n,120,np.uint8)  # 120, not 255: b+1 must not wrap in uint8; d[np.array(C,dtype=np.int64)]=0
for j in range(n):
    v=d.reshape(-1,2,1<<j); a=v[:,0,:].copy(); b=v[:,1,:]
    v[:,0,:]=np.minimum(a,b+1); v[:,1,:]=np.minimum(b,a+1)
rad=int(d.max()); ok=len(C)==len(W) and rad==R
print(('PASS' if ok else 'FAIL'),'n',n,'M',len(W),'distinct',len(C),'radius',rad,'claimed',R)
sys.exit(0 if ok else 1)
