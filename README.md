# All-symbol PIR length need not be subadditive in the demand

**dIHlHIb** · [Four-page paper with the complete certificate](paper.pdf) · [TeX source](paper.tex)

## Prior work and question

Boruchovsky, Gruica, Niemann and Yaakobi ask in [Conjecture 1, first inequality, p. 7](https://arxiv.org/pdf/2601.04041v2#page=7) whether the minimum length of an all-symbol PIR code is subadditive in the number of requests. In their notation the proposed bound is `ASP(k,a+b,q) ≤ ASP(k,a,q) + ASP(k,b,q)` for positive demands a and b. Their Lemma 11 allows repetitions of one matrix. In the functional setting two designs can serve the same fixed set of targets independently. See [Nassar and Yaakobi, Theorem 3(b)](https://arxiv.org/pdf/2001.10770#page=2) and [Kılıç, Ravagnani and Salizzoni, Proposition 2.6](https://arxiv.org/pdf/2508.02586#page=4). In the all-symbol setting a design only needs to support targets it actually stores.

Here each position stores a column of a full-rank binary generator matrix. For any one stored column, a demand of t requires t disjoint sets of positions, each spanning that column. The choice of sets can depend on the target.

## Result

Write A(t) for ASP(14, t, 2). The following bounds give a counterexample.

| Demand | Minimum length | Proof |
| ---: | ---: | --- |
| 9,404,416 | = 18,807,684 | Simplex copies and a count of linear forms |
| 1,929 | ≤ 5,004 | All six-sets on 15 points, with one column deleted |
| 9,406,345 | ≥ 18,812,690 | Forced targets and a bound on pair recoveries |

The separate optima sum to **at most 18,812,688**. The joint optimum exceeds their sum by at least two. For every integer λ ≥ 1148 the gap is at least two with first demand 8192λ and second demand 1929. For λ ≥ 1161 the gap is at least fifteen.

The reason is that a rank-k binary code with more than half as many recoveries as positions must store every nonzero vector. Each unordered pair of distinct column values can recover just one target in a minimal pair. Its contribution is limited by the smaller of the two multiplicities. Summing those limits rules out every joint code up to the threshold.

## Reproduce the finite checks

Run this command in the package directory with Python 3.10 or newer. It uses the standard library, reads local files only and finishes in under five minutes on a typical laptop.

```sh
python3 -B check.py
```

The last line should be `PASS`. The run checks the following.

1. The 89 rows in [triples.txt](triples.txt) agree with the table in the paper's source. Each row gives four decimal integers `r x y z`. Bit i represents point i. The paper omits z because it equals `63 ^ x ^ y`. Rotate the first six and last nine bits within their own blocks by j positions toward higher indices, wrapping around, for j from 0 through r−1. Restart at j = 0 on every row.
2. For target 63, one singleton, 840 pairs and 1,088 triples give 1,929 disjoint XOR representations. The 60 unused words together give one more. This last recovery follows by parity because the XOR of all columns is zero.
3. Delete column 63 and drop bit 14, which is determined by parity. The checker computes rank and verifies 1,929 disjoint representations explicitly for each of the 5,004 remaining targets.
4. The program checks a simplex layer for one representative target, verifies the pair deficits of 278,986 and 838, rejects corrupted data in memory and tests the balancing bound on small multiplicity vectors.

The certificate establishes existence without rerunning a search. The paper proves the general obstruction and the infinite family by hand. The checker never constructs an eighteen-million-column matrix. The PDF can be rebuilt from `paper.tex` with a LaTeX installation including Latin Modern, amsmath, xcolor and hyperref.

## Limits

The second inequality of Conjecture 1 concerns all-symbol batch codes with mixed requests. This proof addresses only the first inequality. It gives bounds for the small summand and the combined demand. It does not determine those two optima or the smallest counterexample.

## Review and licensing

The proofs, programs and text were produced with heavy use of AI systems. One independent AI review re-derived the proofs. No human expert or journal has reviewed this work.

See [CITATION.cff](CITATION.cff) for citation details and [LICENSE](LICENSE) for the MIT license on code and CC BY 4.0 on text and data.

## Partial Lean proof

Lean verifies the complete dimension-14 counterexample, including the punctured six-set code and both infinite families of gaps. It proves the lower bounds against every binary code in that dimension. The counting proof for general dimension and the separate analysis of the intermediate pair counts remain in the paper.

Run `sh check.sh` here with Python 3 and Lean 4.19.0. Set `LEAN` if the executable is outside PATH. See [STATUS.md](STATUS.md) for the statement comparison, limits and [axiom reports](lean/AXIOMS.txt). Some proofs rely on native evaluation. The guide names every affected theorem.
