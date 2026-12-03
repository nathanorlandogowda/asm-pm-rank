# The minimum ±-rank of an alternating sign matrix is ⌈log₂(n+1)⌉

**A counterexample to Conjecture 5.4 of Brualdi and Dahl, *The ±-rank of a (0,±1)-matrix*,
Linear Algebra and its Applications 730 (2026) 318–343, doi:10.1016/j.laa.2025.10.021.**

Author: Nathan Orlando Gowda (Universitas Padjadjaran). Zenodo (all versions, resolves to the latest): [doi:10.5281/zenodo.24769795](https://doi.org/10.5281/zenodo.24769795); v1.0: 10.5281/zenodo.24769796; v1.1: 10.5281/zenodo.24780385. Note: [paper/gowda_asm_pm_rank.pdf](paper/gowda_asm_pm_rank.pdf).

## Statement

For a (0,±1)-matrix A, rank±(A) is the least r such that A = BC with B of size n×r and C of size r×n,
both with entries in {−1, 0, 1} (Definition 1.1 of the paper). Let r±*(𝒜ₙ) be the minimum ±-rank of an
n×n alternating sign matrix (ASM). Brualdi and Dahl conjectured

  r±*(𝒜ₙ) = ⌈2√(n+1) − 2⌉   (Conjecture 5.4),

the minimum *term* rank of an n×n ASM (Brualdi, Kiernan, Meyer, Schroeder, LAA 2013).

**Theorem.** For every n ≥ 1,

  r±*(𝒜ₙ) = min{ rank(A) : A an n×n ASM } = ⌈log₂(n+1)⌉.

Consequently Conjecture 5.4 holds only for n ∈ {1, 2, 3, 4, 5, 8} and fails for n = 6, 7 and every n ≥ 9.
The conjectured value grows like 2√n, the true value like log₂ n (for n = 63: 14 versus 6).

## Smallest counterexample (n = 6; the conjecture predicts 4)

```
A = [ 0  0  0  1  0  0 ]      B = [1 0 0]      C = [ 0  0  0  1  0  0 ]
    [ 0  1  0 -1  1  0 ]          [0 1 0]          [ 0  1  0 -1  1  0 ]
    [ 0  0  0  1  0  0 ]          [1 0 0]          [ 1 -1  1  0 -1  1 ]
    [ 1 -1  1  0 -1  1 ]          [0 0 1]
    [ 0  1  0 -1  1  0 ]          [0 1 0]
    [ 0  0  0  1  0  0 ]          [1 0 0]
```

A is an ASM and A = BC, so rank±(A) ≤ 3 < 4 = ⌈2√7 − 2⌉.
For n = 7, the "ruler" ASM R₃ (A[i][c] = 1 if ν₂(i)+ν₂(c) = 2, −1 if > 2, else 0) has only three distinct
rows, so rank±(R₃) = 3 < 4 = ⌈2√8 − 2⌉.

## Proof

*Upper bound.* rank±(A) ≤ number of distinct rows of A (take B = the 0/1 indicators of the row types and
C = the distinct rows). From an m×m ASM X with k distinct rows we build:

* size 2m+1: rows X, F, X, where m+1 new columns are interleaved as N o N o … o N with the old columns
  (in their order); F is +1 on the new columns and −1 on the old ones;
* size 2m: rows X, S, X without its first row. The first row of X is a unit vector e_p. A new column is put
  before every old column except p, and one more at the end. S is +1 on new columns, −1 on old columns except 0 at p.

New columns are 0 in the copied rows. In both cases every column partial sum stays in {0,1} and ends at 1,
every row alternates, and exactly one new row type appears. Starting from [1], this gives every n in
[2^(k−1), 2^k − 1] an n×n ASM with k = ⌈log₂(n+1)⌉ distinct rows.

*Lower bound.* rank±(A) ≥ rank(A). For an ASM, the column partial sums Tᵢ = A₁ + ⋯ + Aᵢ (i = 0,…,n) are 0/1
vectors with |Tᵢ| = i. So n+1 distinct 0/1 vectors lie in the row space of A. A d-dimensional subspace of ℝⁿ
contains at most 2^d vectors of {0,1}ⁿ (project injectively onto d pivot coordinates). Hence 2^rank(A) ≥ n+1.

## Verification (independent methods)

| Check | Method | Range |
|---|---|---|
| Exhaustive minimum number of distinct rows over **all** ASMs | `code/asm_min.c` | n ≤ 9 (911,835,460 ASMs at n = 9) |
| Independent enumeration: real rank of every ASM (the ruler is the only rank-3 ASM at n = 7) | `code/asm_rank.py` (numpy) | n ≤ 7 |
| Exact real rank of every ASM (fraction-free Bareiss elimination, integer arithmetic): minimum rank 1, 2, 2, 3, 3, 3, 3, 4, attained by 1, 2, 1, 16, 9, 4, 1, 912 ASMs | `code/asm_rank_census_exact.py` → `data/exact_rank_census_n1_8.txt` | n ≤ 8 (10,850,216 ASMs at n = 8) |
| Doubling construction is an ASM with ⌈log₂(n+1)⌉ distinct rows; exact rational rank | `code/construct.py` | n ≤ 300 (rank for n ≤ 80) |
| Ruler family Rₖ: ASM, sign factorisation, exact rank k | `code/ruler_verify.py` | k ≤ 7 (n ≤ 127) |
| Kernel-checked proof of the n = 6 and n = 7 counterexamples | `lean/AsmRank.lean` (Lean 4 + Mathlib) | n = 6, 7 |
| **Kernel-checked proof of the whole theorem for every n ≥ 1**: min ±-rank = ⌈log₂(n+1)⌉ (lower bound for any integer factorization, explicit ASM and explicit factorization), and ⌈log₂(n+1)⌉ = ⌈2√(n+1) − 2⌉ exactly for n ∈ {1,2,3,4,5,8} | `lean/AsmPmRank.lean` (Lean 4.36.0 + Mathlib v4.36.0, no `sorry`, standard axioms only) | all n ≥ 1 |
| Closed-form construction (ruler with rows h…h+d merged, d odd columns deleted) is an ASM, equals B·C with k = ⌈log₂(n+1)⌉ | `code/explicit_construction.py` | n ≤ 700 |

Exhaustive minima (n = 1…9): 1, 2, 2, 3, 3, 3, 3, 4, 4 = ⌈log₂(n+1)⌉; conjectured values: 1, 2, 2, 3, 3, 4, 4, 4, 5.

## Reproduce

```
gcc -O2 -o asm_min code/asm_min.c && ./asm_min 8
python code/construct.py 300
python code/ruler_verify.py
python code/explicit_construction.py 700
python code/asm_rank_census_exact.py 8     # exact rank of every ASM, n ≤ 8 (pure Python; n = 8 is slow)
cd lean && lake env lean AsmPmRank.lean   # inside a Lean 4.36.0 + Mathlib v4.36.0 project
cd lean && lake env lean AsmRank.lean     # n = 6, 7 by direct computation
```

Main theorems in `lean/AsmPmRank.lean` (namespace `AsmPm`); the definitions `IsASM` and `PmRankLE` follow Brualdi–Dahl literally:

| Theorem | Statement |
|---|---|
| `min_pm_rank` | for n ≥ 1, `Nat.clog 2 (n + 1)` = ⌈log₂(n+1)⌉ is the least r such that some n×n ASM A satisfies `PmRankLE A r` |
| `pmRank_lower` | lower bound: an n×n ASM with a (0,±1) factorization of inner dimension r has ⌈log₂(n+1)⌉ ≤ r |
| `Amat_isASM`, `factor`, `Amat_pmRank` | the construction (`Amat`, the explicit n×n ASM) is an ASM and equals `Bmat * Cmat` |
| `conjecture_compare` | ⌈log₂(n+1)⌉ ≤ ⌈2√(n+1) − 2⌉, with equality exactly for n ∈ {1, 2, 3, 4, 5, 8} |
| `main` | `min_pm_rank` and the equality case of `conjecture_compare` together |
| `n6_min` | the minimum for n = 6 is 3 |

`#print axioms` for `min_pm_rank`, `main`, `conjecture_compare`, `n6_min` and `n6_conj` gives `propext`, `Classical.choice`, `Quot.sound` only (see `lean/axioms.txt`); the other theorems in the table are used inside these proofs.

Computations and drafting were assisted by an AI system; all results were checked as described above.
