"""Subset DP for all r-machine subproblems and exact makespan bounds for Joan's family."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import chain, combinations
import json


@cache
def optimal_squares(jobs, machines):
    # dp[s,mask] is the minimum square cost using at most s bins. Anchor one job
    # in the last nonempty bin to enumerate all unordered splits just once.
    volumes = [0]
    for w in jobs:
        volumes += [x+w for x in volumes]

    @cache
    def dp(s, mask):
        if not mask or s == 1:
            return volumes[mask]**2
        bit = mask & -mask
        rest = mask ^ bit
        part = rest
        best = volumes[mask]**2
        while True:
            take = part | bit
            best = min(best, volumes[take]**2 + dp(s-1, mask ^ take))
            if not part:
                return best
            part = (part-1) & rest

    return dp(machines, len(volumes)-1)


def check(r, t, offset):
    n = r-1
    k = 2*n*t
    B = (5*n+1)*t-1+offset
    local = [(B,k)] + [(j,3*k-1-j) for j in range(k,2*k)]
    optimal = [(B,), (k,k,k)] + [(j,3*k-j) for j in range(k+1,2*k)]
    jobs = [B,k,k,k] + [j for j in range(k+1,2*k) for _ in range(2)]
    for schedule in [local, optimal]:
        assert len(schedule)==k+1 and Counter(chain.from_iterable(schedule))==Counter(jobs)
    upper = max(map(sum,optimal))
    lower = (sum(jobs)+k)//(k+1)
    assert upper == lower == 3*k
    bad, total, witness = 0, 0, None
    for indices in combinations(range(k+1),r):
        machines = [local[j] for j in indices]
        sorted_jobs = tuple(sorted(chain.from_iterable(machines)))
        cost = sum(sum(bin_)**2 for bin_ in machines)
        minimum = optimal_squares(sorted_jobs,r)
        assert minimum <= cost
        total += 1
        if minimum < cost:
            bad += 1
            if witness is None:
                witness = dict(machines=indices, jobs=sorted_jobs, old=cost, minimum=minimum)
    assert (bad==0) == (offset==0)
    ratio = Fraction(max(map(sum,local)),upper)
    if offset == 0:
        assert Fraction(7*r-6,6*r-6)-ratio == Fraction(1,6*n*t)
    return dict(r=r,t=t,k=k,B=B,threshold_offset=offset,subsets=total,improvable=bad,
                first_improvement=witness,optimal_makespan=upper,ratio=str(ratio))


if __name__ == "__main__":
    rows = [check(r,t,off) for r,t in [(2,4),(3,2),(4,2),(3,10),(4,4)] for off in (0,1)]
    print(json.dumps(rows,indent=2))
