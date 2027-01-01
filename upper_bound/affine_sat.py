"""Exact CNF solver using affine constraints and residual branching.
No polynomial-time claim: exponential in non-affine branching depth.
Literals are signed, one-based variable indices.
"""


def solve(n, clauses):
    clauses = tuple(tuple(c) for c in clauses)
    if n < 0 or any(not 1 <= abs(x) <= n for c in clauses for x in c):
        raise ValueError('invalid variable index')
    clauses = tuple(tuple(sorted(set(c))) for c in clauses)
    clauses = tuple(c for c in clauses if not any(-x in c for x in c))
    stats = {'nodes': 0, 'affine_rows': 0, 'max_depth': 0}

    def search(cs, rows, depth):
        stats['nodes'] += 1
        stats['max_depth'] = max(stats['max_depth'], depth)
        # Group clauses by support; a complete parity half-cube is an XOR.
        groups = {}
        for c in cs:
            if not c: return None
            key = tuple(sorted(abs(x) for x in c))
            mask = sum(1 << (abs(x)-1) for x in c if x < 0)
            groups.setdefault(key, {})[mask] = c
        residual = []
        for key, patterns in groups.items():
            parities = {m.bit_count() % 2 for m in patterns}
            if len(parities) == 1 and len(patterns) == 1 << (len(key)-1):
                rows.append((sum(1 << (i-1) for i in key), 1-next(iter(parities))))
                stats['affine_rows'] += 1
            else: residual.extend(patterns.values())
        # Gaussian elimination over GF(2), highest pivot first.
        basis = {}
        for m, b in rows:
            while m:
                p = m.bit_length()-1
                if p not in basis:
                    basis[p] = (m,b); break
                q,d = basis[p]; m ^= q; b ^= d
            if not m and b: return None
        def reduce(m,b):
            for p in sorted(basis,reverse=True):
                if m >> p & 1:
                    q,d = basis[p]; m ^= q; b ^= d
            return m,b
        # Decide each residual literal if implied by affine system.
        active=[]
        for c in residual:
            unknown=[]
            for x in c:
                m,b=reduce(1 << (abs(x)-1), int(x < 0))
                if not m and b: break  # literal true
                if m: unknown.append(x)
            else:
                if not unknown: return None
                active.append(tuple(unknown))
        if not active:
            value=0
            for p,(m,b) in sorted(basis.items()):
                if ((m & value).bit_count() % 2) != b: value |= 1 << p
            return tuple(bool(value >> i & 1) for i in range(n))
        x=min(active,key=len)[0]
        for v in (int(x>0),int(x<0)):
            ans=search(tuple(active),list(basis.values())+[(1 << (abs(x)-1),v)],depth+1)
            if ans is not None: return ans
        return None
    return search(clauses,[],0),stats
