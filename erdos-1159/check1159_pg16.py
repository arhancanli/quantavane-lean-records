# Independent exact check (D4 step 41, 12 Dec 2026) for Erdos1159PG16.lean: Singer plane of order 16 on Z_273,
# lines D+j; S = multiples of 7. Checks planarity, loads, reds, and finds the exists_config witnesses.
N=273; D=[0,27,59,75,83,87,89,90,108,125,130,159,169,182,227,236,247]; S=[x for x in range(N) if x%7==0]
def on(p,j,D=D): return (p-j)%N in set(D)
def planar(D): return sorted((a-b)%N for a in D for b in D if a!=b)==list(range(1,N))
pl=planar(D)
# direct incidence check: every two distinct points on exactly one line (independent of the difference-set argument)
lines=[set((d+j)%N for d in D) for j in range(N)]
inc=all(sum(1 for L in lines if x in L and y in L)==1 for x in range(N) for y in range(x+1,N))
loads=[len(set(S)&L) for L in lines]
cfg=None
for p1 in range(N):
  for l2 in range(N):
    if on(p1,l2): continue
    for l3 in range(N):
      if l3==l2 or on(p1,l3): continue
      p2=[p for p in range(N) if on(p,l2) and on(p,l3)][0]
      for l1 in range(N):
        if on(p2,l1): continue
        c=[p for p in range(N) if on(p,l2) and not on(p,l1) and not on(p,l3)]
        if c: cfg=(p1,p2,c[0],l1,l2,l3); break
      if cfg: break
    if cfg: break
  if cfg: break
D2=D[:-1]+[248]
print("planar",pl,"incidence_unique",inc,"|S|",len(S),"loads min",min(loads),"max",max(loads),"count4",loads.count(4))
print("red1 (<=3) holds?",max(loads)<=3,"| red3 D[-1]=248 planar?",planar(D2), "| 1 in D?",1 in D, "| config",cfg)
print("RESULT", "PASS" if pl and inc and min(loads)>=1 and max(loads)<=4 and max(loads)>3 and not planar(D2) and 1 not in D else "FAIL")
