"""Direct integer replay of the width-four witness (standard-library Python 3.10+).

Inputs are the packed constants in Solution/K4Data.lean, not the Lean build,
the lookup hints, generated C++ code or the search files. Enumerate both
colours, both tails and all incoming scenarios. Do not use minima over tails,
representatives of swap orbits, or a test of only one weight per swapped pair.
This checks finite inequalities. The analytic implication is handled by Lean.
"""
import hashlib, itertools, json, pathlib, re, sys

DATA = "cbcfc106034e5a729932fec744345fe2fd337c19e70797c92977d4b446fe5163"
X, T, D, B, M = 108946200391151, 53794443759467, 10**14, 2**48, 2**29
N = 6**3
SCENARIOS = tuple((a,b) for a in range(3) for b in range(3) if abs(a-b) <= 1)

def require(ok, why):
    if not ok:
        raise ValueError(why)

def load(path):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest()==DATA, "different source edition")
    s = raw.decode("utf-8")
    require(f"⟨table,{X},{T},{D},{B},{M},val⟩" in s, "parameters")
    # Decimal leaves in order in the fixed row-page tree. The last bit is a sentinel.
    part = s.split("def rowPage ",1)[1].split("def row ",1)[0]
    pages = [int(n) for n in re.findall(r"(?m)^  ([0-9]+)",part)]
    require(len(pages)==302, "page count")
    rows = []
    for page in pages:
        m = min(24,7242-len(rows))
        for _ in range(m):
            page, x = divmod(page,2**166)
            key = x % 65536
            a,b = divmod(key,N)
            columns = [((x >> (16+30*j)) % 2**30)-M for j in range(5)]
            require(a < N and a%6 < 3, "canonical colour")
            rows.append((a,b,columns))
        require(page==1, "end of page")
    prices = [tuple(map(int,t)) for t in re.findall(r"\((\d+),(\d+)\)",s.split("#[",1)[1])]
    require(len(rows)==7242 and len(prices)==8, "dimensions")
    for i,(p,q) in enumerate(prices):
        require((q,p)==prices[7-i] and min(p,q)>0,"colour reversal")
        require(100*X*T*p <= 99*D*D*q, "boundary factor")
    require(X**5000 * T**691 > D**5691, "strict power")
    return rows,prices

def decode(i):
    return tuple(divmod((i//(6**j))%6,3) for j in range(4))

def reverse(i):
    return sum((3*(1-a)+r)*6**j for j,(a,r) in enumerate(decode(i)[:3]))

def advance(y,h,c):
    # Recompute the edit recurrence on a full opposite arm of length four.
    word = 0
    for bit,offset in reversed(decode(y)):
        r = offset-1
        # Three candidate operations on a DP cell, relative to the same entry.
        g = min(1, r+c+1, r+int(h!=bit))
        t = r+c-g
        require(-1<=t<=1 and -1<=g<=1, "invalid increment")
        word = 6*word + 3*bit + (t+1)
        c = g
    return word,c

def check(path):
    rows,prices = load(path)
    # Lookup by the two literal arms. No rank table is read.
    P = [[None]*(6*N) for _ in range(6*N)]
    cores = set()
    for r,s,values in rows:
        for a,b in ((r,s),(reverse(r),reverse(s))):
            require((a,b) not in cores,"duplicate")
            cores.add((a,b))
            for i in range(6):
                col = 3*((i//3)^((b%6)//3))+i%3
                val = values[2 if col==5 else col]
                require(val<=M,"boundary amount")
                for j in range(6):
                    P[a+i*N][b+j*N] = val
    seed = sum(2*6**j for j in range(4))
    require(P[seed][seed] is not None,"initial state")
    # Physical incoming differences are -1,0,1. Index them by 0,1,2.
    trans = [[advance(y,h,c) for h in (0,1) for c in (-1,0,1)] for y in range(6*N)]
    scores = [[None]*(6*N) for _ in range(6*N)]
    for a,b in cores:
        price = prices[sum(bit*2**j for j,(bit,_) in enumerate(decode(a)[:3]))]
        # Each possible fourth entry is visited, including unreachable states.
        for i,j in itertools.product(range(6),repeat=2):
            y = b+j*N
            costs = []
            for h in (0,1):
                p,q = price if h==0 else price[::-1]
                for c in range(3):
                    ny,g = trans[y][3*h+c]
                    nx = 6*a + 3*h + (1-g)
                    v = P[nx][ny]
                    require(v is not None, "successor missing")
                    top,bot = B*X*p*v, 2*D*q
                    if g==-1:
                        top,bot = top*D,bot*T
                    elif g==1:
                        top,bot = top*T,bot*D
                    # Signed ceiling, with exact arithmetic even for a negative potential.
                    costs.append(-((-top)//bot))
            scores[a+i*N][y] = max(costs[u]+costs[3+v] for u,v in SCENARIOS)
    count,negative = 0,0
    min_pair,min_gap = None,None
    for x,row in enumerate(P):
        for y,p in enumerate(row):
            if p is None:continue
            require(P[y][x] is not None, "swapped state missing")
            pair = p+P[y][x]
            gap = B*pair-scores[x][y]-scores[y][x]
            require(pair>0 and gap>0, ("failed pair",x,y))
            min_pair = pair if min_pair is None else min(pair,min_pair)
            min_gap = gap if min_gap is None else min(gap,min_gap)
            negative += int(p<0)
            count += 1
    require(count==7242*2*36 and len(SCENARIOS)==7, "coverage")
    return dict(status="passed",source_sha256=DATA,canonical_cores=len(rows),
                full_oriented_states=count,negative_orientations=negative,
                transitions=count*6,scenario_scores=count*7,minimum_pair=min_pair,
                minimum_rounded_slack=min_gap,scale=B,strict_power=True,
                threshold=[691,2500],scope="finite inequalities in a separate implementation, internal check")

if __name__=="__main__":
    require(len(sys.argv)<=2,"provide at most the path to K4Data.lean")
    src=pathlib.Path(sys.argv[1]) if len(sys.argv)==2 else pathlib.Path(__file__).resolve().parents[1]/"Solution/K4Data.lean"
    print(json.dumps(check(src),indent=2))
