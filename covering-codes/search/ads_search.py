# ads_search.py: systematic amalgamated-direct-sum (ADS) search over a pool of binary covering codes.
# Public copy of the lab's d3s26/ads26.py (12 Dec 2026); only the file paths changed. Pool = every code file in
# ../codes/K2_*/ with n <= 22, the partner codes in partners/ (small codes at Keri's value found by wtabu, K(11,2)
# 44, K(12,2) 78, K(14,3) 64), repetition codes rep1..rep23, F_2^2..4, Hamming 7/15, plus the n = 25 and n = 28
# codes at coordinate 0. Keri's binary table: keri_binary.tsv. usage: python3 ads_search.py [OUTDIR]
import glob, os, re, numpy as np, itertools, json, sys
HERE=os.path.dirname(os.path.abspath(__file__)); RC=os.path.dirname(HERE); OUT=sys.argv[1] if len(sys.argv)>1 else 'ads_out'; os.makedirs(OUT,exist_ok=True)
U={}
for l in open(HERE+'/keri_binary.tsv'):
    if l.startswith('#') or not l.strip(): continue
    f=l.rstrip('\n').split('\t')
    if f[0]=='2':
        try: U[(int(f[1]),int(f[2]))]=int(f[4])
        except: pass
def rd(p): return sorted({int(s.strip()[::-1],2) for s in open(p) if s.strip()})
def dist(n,C):
    d=np.full(1<<n,120,np.uint8); d[np.array(C,dtype=np.int64)]=0
    for j in range(n):
        v=d.reshape(-1,2,1<<j); a=v[:,0,:].copy(); b=v[:,1,:]
        v[:,0,:]=np.minimum(a,b+1); v[:,1,:]=np.minimum(b,a+1)
    return d
def analyse(name,n,C):
    C=np.array(C,dtype=np.int64); r=int(dist(n,C).max()); opts={}
    for i in range(n):
        m=((C>>i)&1).astype(bool); A1=C[m]; A0=C[~m]
        if len(A0)==0 or len(A1)==0: continue
        nm=int(dist(n,A0).astype(np.int16).__add__(dist(n,A1)).max())
        Rp=max(r,(nm-1+1)//2)
        if Rp>r+1: continue
        key=(min(len(A0),len(A1)),max(len(A0),len(A1)),Rp)
        opts.setdefault(key,i)
    return dict(name=name,n=n,K=len(C),R=r,opts=[(a0,a1,Rp,i) for (a0,a1,Rp),i in opts.items()],words=[int(c) for c in C])
pool=[]
def add(name,n,C):
    if n>22 or len(C)>20000: return
    pool.append(analyse(name,n,C))
for p in sorted(glob.glob(RC+'/codes/K2_*/*.txt')):
    n=int(re.search(r'K2_(\d+)_',p).group(1)); add(os.path.relpath(p,RC),n,rd(p))
best={}
for p in glob.glob(HERE+'/partners/*_M*.txt'):
    W=rd(p); n=len(open(p).readline().strip()); k=(n,os.path.basename(p).split('_M')[0])
    if k not in best or len(W)<len(best[k][1]): best[k]=(p,W)
for (n,_),(p,W) in sorted(best.items()): add(os.path.relpath(p,RC),n,W)

def analyse_at(name,n,C,coords):
    C=np.array(C,dtype=np.int64); d=dist(n,C); r=int(d.max()); del d; opts={}
    for i in coords:
        m=((C>>i)&1).astype(bool); A1=C[m]; A0=C[~m]
        d0=dist(n,A0); d0+=dist(n,A1); nm=int(d0.max()); del d0
        Rp=max(r,(nm-1+1)//2); print('BIG',name,'n',n,'R',r,'coord',i,'norm',nm,'Rp',Rp,'split',len(A0),len(A1)); sys.stdout.flush()
        opts.setdefault((min(len(A0),len(A1)),max(len(A0),len(A1)),Rp),i)
    return dict(name=name,n=n,K=len(C),R=r,opts=[(a0,a1,Rp,i) for (a0,a1,Rp),i in opts.items()],words=[int(c) for c in C])
for p,n,cs in ((glob.glob(RC+'/codes/K2_25_7/*.txt')[0],25,[0]),(glob.glob(RC+'/codes/K2_28_8/*.txt')[0],28,[0])):
    pool.append(analyse_at(os.path.relpath(p,RC),n,rd(p),cs))
for m in range(1,24): add(f'rep{m}',m,[0,(1<<m)-1])
for m in range(2,5): add(f'F2^{m}',m,list(range(1<<m)))
def ham(r):
    n=(1<<r)-1; return n,[x for x in range(1<<n) if all(bin(x & sum(1<<(c-1) for c in range(1,n+1) if (c>>b)&1)).count('1')%2==0 for b in range(r))]
for r in (3,4): n,W=ham(r); add(f'ham{n}',n,W)
print('POOL',len(pool),'codes'); sys.stdout.flush()
def pairs(P,Q):
    out={}
    for x,y in itertools.combinations_with_replacement(P,2) if Q is None else itertools.product(P,Q):
        for (a0,a1,R1,i) in x['opts']:
            for (b0,b1,R2,j) in y['opts']:
                n=x['n']+y['n']-1; R=R1+R2; s0=a0*b0+a1*b1; s1=a0*b1+a1*b0; K=min(s0,s1)
                if (n,R) in U and K<U[(n,R)] and K<out.get((n,R),(10**12,))[0]:
                    out[(n,R)]=(K,x['name'],i,R1,(a0,a1),y['name'],j,R2,(b0,b1),'flip' if s1<s0 else 'same')
    return out
L1=pairs(pool,None)
# level 2: build beats with n <= 20 explicitly
byname={c['name']:c for c in pool}
def build(x,i,y,j,flip):
    n1,n2=x['n'],y['n']; W=[]
    for c1 in x['words']:
        t=(c1>>i)&1; lo=c1 & ((1<<i)-1); hi=c1>>(i+1); c1p=lo|(hi<<i)   # drop coord i -> length n1-1
        for c2 in y['words']:
            u=((c2>>j)&1)^(1 if flip=='flip' else 0)
            if u!=t: continue
            lo2=c2&((1<<j)-1); hi2=c2>>(j+1); c2p=lo2|(hi2<<j)
            W.append(c1p | (t<<(n1-1)) | (c2p<<n1))
    return n1+n2-1,sorted(set(W))
lev2=[]
for (n,R),v in sorted(L1.items()):
    if n<=20 and v[0]<=6000:
        K,xn,i,R1,_,yn,j,R2,_,fl=v; nn,W=build(byname[xn],i,byname[yn],j,fl)
        a=analyse(f'L2[{xn}@{i} x {yn}@{j} {fl}]',nn,W); lev2.append(a)
        print('L2',n,R,K,'built',len(W),'radius',a['R'],'normal-opts',len(a['opts']))
L2=pairs(lev2,pool) if lev2 else {}
allb={}
for D,lab in ((L1,'L1'),(L2,'L2')):
    for k,v in D.items():
        if k not in allb or v[0]<allb[k][0][0]: allb[k]=(v,lab)
json.dump({f'{k[0]},{k[1]}':[list(v[0]),v[1]] for k,v in allb.items()},open(OUT+'/beats.json','w'),indent=0,default=str)
json.dump([{k:v for k,v in c.items() if k!='words'} for c in pool],open(OUT+'/pool.json','w'),default=str)
print('BEATS',len(allb))
for (n,R),(v,lab) in sorted(allb.items()):
    print(f'K({n},{R}) <= {v[0]} (Keri {U[(n,R)]}) {lab} {v[1]}@{v[2]} R{v[3]} {v[4]} x {v[5]}@{v[6]} R{v[7]} {v[8]} {v[9]}')
