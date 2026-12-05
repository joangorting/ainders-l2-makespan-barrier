# The limitation of r-machine stability

This construction raises the distinguished job size B in Mamageishvili and Penna’s 7/6 family. Their Theorem 3.1 uses B = (5k−1)/2. Their conclusion calls for global properties, and their MathOverflow question identifies the limitation of inequalities from two or three machines. The contribution here is a quantitative lower bound for each fixed r, namely (7r−6)/(6r−6), on the worst makespan ratio among r-stable schedules. A matching upper bound would require a separate proof. [Mamageishvili and Penna, §§3 and 5](https://arxiv.org/pdf/1512.03484). [MathOverflow 249345](https://mathoverflow.net/questions/249345/l-2-minimizing-makespan-vs-l-infty-minimizing-makespan).

For any integer r ≥ 2 write n = r−1. For an integer t ≥ 1 set k = 2nt and B = (5n+1)t−1. On k+1 identical machines use one job of size B, three jobs of size k and two jobs of every integer size from k+1 through 2k−1.

Give one machine (B,k). For each j from k through 2k−1 give another machine (j,3k−1−j). Reflection permutes that interval, so these k pairs consume each of its sizes exactly twice. Their common load is L = 3k−1. The distinguished load H = B+k exceeds L by (n+1)t.

Any r selected ordinary machines are already balanced. If the selection includes the distinguished machine, consider the new load T of the machine containing B and the other n loads x. Conservation gives Σx = H+nL−T. Either T=B or T≥H, since every companion has size at least k. Use Σx² ≥ 2cΣx−nc², obtained by adding (x−c)² ≥ 0. For T=B, take c=L+2t. Substitution gives T²+2cΣx−nc² = H²+nL². For T≥H, take c=L. The lower bound exceeds the original cost by (T−H)²+2(T−H)(H−L) ≥ 0. Thus every selected r-machine schedule minimizes the sum of squares.

For the optimal makespan, use one singleton B, one triple (k,k,k), and the pairs (j,3k−j) for k+1 ≤ j ≤ 2k−1. The same reflection count shows this is exactly the original multiset. B ≤ 3k, so the schedule attains 3k. Its total mass B+3k² exceeds (k+1)(3k−1) because B ≥ 2k. Every load is an integer, proving optimality.

The constructed ratio is ((7n+1)t−1)/(6nt). The gap to (7n+1)/(6n) is exactly 1/(6nt). The latter exceeds 7/6 by 1/(6n). The family gives a lower bound for r-stable schedules. Global minimization of squared loads is the separate question in [MathOverflow 249345](https://mathoverflow.net/questions/249345/l-2-minimizing-makespan-vs-l-infty-minimizing-makespan).

## Verification scope

Stable.lean checks the integer tangent bound, uniform and special subset cases, the minimum companion size argument, the makespan capacity obstruction, parameter range, ratio identities and a reciprocal-error witness. The two explicit job pairings and their interval bijections are given above. replay.py independently checks those multisets and solves every r-machine subset by exact subset DP in the listed finite instances. At B+1 it finds a strict improvement in every tested family. All instance and ratio arithmetic uses integers or reduced fractions.
