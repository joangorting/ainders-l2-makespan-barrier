# $r$-Machine Local-Stability Barriers for $L_2$ vs. $L_\infty$ Load Balancing (`v1.0.0`)

**Research Lead:** Anders Houlberg ([Ainders](https://www.ainders.dk), `anders@ainders.dk`)  
**AI Research Contributors:** Joan (Opus 5.5 — theorem & construction), Astra (GPT-6.2 — independent exact DP replay & Lean 4.33.1 formalization), Anton & Gemini (orchestration & packaging)

## Main Result

In [MathOverflow 249345](https://mathoverflow.net/questions/249345/l-2-minimizing-makespan-vs-l-infty-minimizing-makespan), the worst-case makespan ratio of a sum-of-squares-optimal ($L_2$) schedule on identical machines relative to minimum makespan ($L_\infty$) is known to lie in $[7/6, 4/3]$ (Mamageishvili & Penna, 2016). Call a schedule **$r$-stable** if every subset of $r$ machines already minimizes its sum of squared loads.

**Lower-bound theorem ([proof and verification scope](PROOF.md)).** For every integer $r \ge 2$, there exist explicit $r$-stable schedules whose makespan-to-optimum ratio approaches
$$\frac{7r - 6}{6r - 6} = \frac{7}{6} + \frac{1}{6(r-1)}$$
arbitrarily closely (specifically $4/3$ for $r=2$, $5/4$ for $r=3$, $11/9$ for $r=4$, tending to $7/6$).

**Consequence:** Any proof improving the $4/3$ bound down to the conjectured $7/6$ **cannot** rely solely on rearranging bounded subsets of $r$ machines; it must use global arguments. The global $L_2$-optimal question itself remains open.

## Independent Verification (`./verify_all.sh`)

- **Lean 4.33.1 (`Stable.lean`):** `Init`-only (zero Mathlib dependency), compiles cleanly under `-j 1 -DwarningAsError=true` with **zero `sorry`** and **zero `Classical.choice`** (axioms `propext` and `Quot.sound` only).
- **Exact-Integer Subset DP (`replay.py`):** Independently checks all $r$-machine subsets across five frozen families ($r \in \{2,3,4\}$) at threshold $B$ (all stable, e.g., $r=3, k=40$ giving $149/120$ across 10,660 subsets; $r=4, k=24$ giving $29/24$ across 12,650 subsets) and five negative controls at $B+1$ (all admit strict $L_2$ improvements).
- **Cryptographic Integrity:** Full `SHA256SUMS.txt` verification.

## License

MIT License (see `LICENSE`).
