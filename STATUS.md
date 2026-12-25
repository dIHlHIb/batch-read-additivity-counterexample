# Partial Lean proof

Write q for the paper's λ. The alphabet in these files is always binary. Names below are in namespace PIR.

| Claim | Coverage |
|---|---|
| A(8192q) = 16383q for q>0 | PROVED in full by [simplex](lean/Simplex.lean) and quota |
| A(1929) ≤ 5004 | PROVED in full by [sixSets](lean/Six.lean), including rank and all targets |
| Joint lengths ≥16383q+5006 from 1148, ≥16383q+5019 from 1161 | PROVED in full by [joint and stronger](lean/Pairs.lean) |
| Separate sum ≤16383q+5004 and gaps ≥2 and ≥15, including q=1148 | PROVED in full by separation. [at1148](lean/Checks.lean) gives the numerical joint lower bound. |
| General rank, weight and forcing argument | PROVED in part. [weight, quota and force](lean/Forms.lean) give the weight bound, aggregate inequality and occurrence if length < 2t in dimension 14. The quantitative multiplicity bound for every v is not a theorem here. |
| Pair and balancing inequalities (1)–(2) | PROVED in part. obstruction gives the needed combined inequality at k=14. No general-k theorem, exact minimal-pair count, balancing equality classification or separate deficit table. |
| Six-set intermediate steps | PROVED in part. Projected partition checks, transport, puncture and final rank are verified. The general parity-space isomorphism, combinatorial counts, parity derivation for the residual group and arbitrary punctures are not separate results. |
| External checker behavior and corruptions, mixed requests, smallest parameters or exact joint and small optima | NOT covered |

## Representation and proof

* [V](lean/Counting.lean) is BitVec 14. U lists 1 through 16383 exactly once, Vs prepends zero, total sums natural values. A code is a list, so equal values occupy distinct positions. dot takes the parity of the 14 bits of the bitwise intersection. Rank says that no nonzero form vanishes on every column, equivalent to full row rank by the left nullspace criterion.
* xorSum starts at zero. Reads v t c requires exactly t groups, each summing to v, with their concatenation and unused entries a permutation of c. Permutation preserves multiplicities, hence positions can be assigned disjointly. Conversely a binary spanning witness retains just coefficient-one positions. Code requires Rank and Reads for **each stored value**, with a new grouping allowed for each target. Empty groups can only serve zero. Even under a nonempty-read convention one may delete zeros without affecting any nonzero target or rank. The lower bounds allow zeros. Both exhibited codes use nonzero columns.
* mult counts a nonzero value and assigns zero mass to zero. supply sums min(m_x,m_(x XOR v)) over Vs, counting ordered pairs. credit adds twice the length and four times m_v. Each group for nonzero v contributes at least six, and concatenation is superadditive. row bounds the sum of min(a,m_y) by (16383−u)q+ua, splitting at a=q. Summing and subtracting the diagonal at v=0 yields obstruction with length **at most** 16383q+u and u≤16383. This avoids padding and minimalization. With equality in the length expression and t=8192q+b it reduces to 2·16383·(3b−u) ≤ u(u+3). joint and stronger derive the strict half-length test by contradiction.
* layers repeats U, with the zero partner removed in each XOR matching. [Checks](lean/Checks.lean) proves fewer by retaining a prefix of groups. Consequently jointExists supplies a joint code for every q using q+1 layers. The inequalities and witnesses express the comparison of minima without defining an optimization operator.
* words filters 15-bit integers for weight six. small erases 63 then projects to the low 14 bits. packs starts with [63], takes one ordered representative x < x XOR 63 of each eligible pair, and expands rows by turn (separate positive shifts modulo 6 and 9). table prepends the unused group then projects. [fromTable](lean/Puncture.lean) checks 1930 sums, sorted multiset equality including 63, all forms on small, invariance under 14 swaps, and reach x 12 = x on every remaining target. swap toggles bit i by the parity of all other bits, exchanging it with the omitted parity bit. nextIndex selects a missing low bit or an extra high bit according to parity. reach recursively transports 63, falling back to 63 when no index is found. The explicit equality check is essential. Twelve is a routing bound for this finite table. puncture discards the group containing 63.

## Rebuilding and trust

Run `sh check.sh` in this directory with Python 3 and Lean 4.19.0 on PATH. You may also set `LEAN` to the executable. The script uses the installed standard library, builds serially in a fresh temporary directory, prints the axioms and compares them with [the recorded output](lean/AXIOMS.txt). It needs no downloads.

The proof checks rely on Lean's kernel and standard library. The allowed standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The following theorems also depend on `Lean.ofReduceBool` and therefore trust native evaluation and the compiler. `PIR.sixSets` uses `native_decide` directly. `PIR.separation` uses it through `sixSets`. The universal lower bounds and `simplex` are independent of this computation.

As with the paper, the formalization and its review used AI extensively. No human expert or journal has reviewed this work.
