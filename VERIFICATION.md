# C38 verification record (2026-12-03)

Source: R. A. Brualdi and G. Dahl, "The ±-rank of a (0,±1)-matrix", Linear Algebra Appl. 730 (2026)
318-343, doi:10.1016/j.laa.2025.10.021 (Q1). Definition 1.1: rank±(A) = least r with A = BC, B (m x r), C (r x n),
entries of B, C in {0,±1}. Conjecture 5.4: r±*(A_n) := min{rank±(A) : A an n x n ASM} = ceil(2 sqrt(n+1) - 2)
(formula read from the article's MathML speech text: "left ceiling 2 the square root of n plus 1 minus 2").

RESULT (complete resolution):  r±*(A_n) = min{rank(A) : A in A_n} = ceil(log2(n+1)) for every n >= 1.
Hence Conjecture 5.4 holds exactly for n in {1,2,3,4,5,8} and FAILS for n = 6, 7 and every n >= 9;
the ratio between the conjectured and true values tends to infinity (sqrt vs log).

Proof outline
- rank±(A) >= rank(A) (paper, Lemma 2.3) and rank±(A) <= #distinct rows of A (B = 0/1 row-type indicators,
  C = the distinct rows).
- Lower bound: the column partial sums T_i = A_1 + ... + A_i (i = 0..n) of an ASM are 0/1 vectors with |T_i| = i,
  so n+1 distinct 0/1 vectors lie in the row space of A. A d-dimensional subspace of R^n contains at most 2^d
  vectors of {0,1}^n (Odlyzko's lemma: project injectively onto d pivot coordinates). So 2^rank(A) >= n+1.
- Upper bound (doubling): from an m x m ASM X with k distinct rows build
    size 2m+1:  rows X, F, X  (m+1 new columns interleaved N o N o ... o N; F = +1 on new, -1 on old columns);
    size 2m  :  rows X, S, X minus its first row x_1 = e_p (new columns interleaved around the old columns other
                than p, old columns keep their order; S = +1 on new, -1 on old except 0 at p).
  Column partial sums stay 0/1 (checked case by case), rows alternate, and exactly one new row type appears.
  Starting from [1], every n in [2^(k-1), 2^k - 1] gets an ASM with k = ceil(log2(n+1)) distinct rows.
- For n = 2^k - 1 this is the "ruler" ASM R_k[i][c] = +1 if v2(i)+v2(c) = k-1, -1 if > k-1, else 0.

Independent checks
1. asm_min.c (C): exhaustive enumeration of all ASMs, n <= 9 (911,835,460 ASMs at n = 9; ASM counts
   1,2,7,42,429,7436,218348,10850216,911835460 are the known ASM numbers). Minimum number of distinct rows:
   1,2,2,3,3,3,3,4,4 = ceil(log2(n+1)); min real rank (mod-p elimination) agrees.
2. asm_rank.py (Python/numpy): independent ASM enumeration n <= 7, histogram of real ranks; min rank
   1,2,2,3,3,3,3 (n = 6: 4 ASMs of rank 3; n = 7: exactly 1, the ruler).
3. construct.py (Python, exact Fractions): the doubling construction for every n <= 300 is an ASM with exactly
   ceil(log2(n+1)) distinct rows; exact rational rank equal to that for n <= 80.
4. ruler_verify.py (exact): R_k for k <= 7 is an ASM, R_k = B C with sign matrices, exact rank k.
5. Lean 4 + Mathlib (lean/AsmRank.lean): kernel-checked that the 7 x 7 ruler and a 6 x 6
   ASM are ASMs with sign factorisations of inner dimension 3, and ceil(2 sqrt(n+1) - 2) = 4 for n = 6, 7.

Smallest counterexample (n = 6), rows:  e4 ; (0,1,0,-1,1,0) ; e4 ; (1,-1,1,0,-1,1) ; (0,1,0,-1,1,0) ; e4.

## Wording re-check against the published article (2026-12-03, ScienceDirect, open access CC BY)
Brualdi & Dahl, LAA 730 (2026) 318-343 (online 1 Feb 2026), PII S0024379525004288.
- Def 1.1: "the smallest integer r such that A has a factorization A = BC (real arithmetic), where B is an m x r
  (0,±1)-matrix and C is an r x n (0,±1)-matrix." -> identical to ours (PmRankLE).
- Sec 5: "an alternating sign matrix, or ASM for short, is an n x n (0,±1)-matrix such that, ignoring 0s, the 1s and
  -1s in each row and column alternate, beginning and ending with a 1". (Our Lean uses the equivalent partial-sum form;
  the full Lean file now also proves equivalence / uses the literal form - see lean/.)
- Sec 5.2: "For any class C_n of n x n (0,±1)-matrices let r*±(C_n) = min{rank±(A) : A in C_n}. Consider again the
  class A_n of n x n ASMs." Conjecture 5.4: r*±(A_n) = ceil(2 sqrt(n+1) - 2). No restriction on n.
- Sec 7 (Coda) repeats: "Conjecture 5.4 asks for the minimum ±-rank of alternating sign matrices." Nothing retracts it.
- Their Theorem 5.5 only shows inf r*±(A_n)/n = 0 (via B_n with rank 2p at n = p(p+2)); it does not give log2.

## Full formal proof and hostile-referee review (2026-12-03)

**Lean, every n.** `release/lean/AsmPmRank.lean` (Lean 4.36.0, Mathlib v4.36.0), no `sorry`, axioms only
propext / Classical.choice / Quot.sound. Statements:
- `min_pm_rank (hn : 1 ≤ n) : IsLeast {r | ∃ A : Matrix (Fin n) (Fin n) ℤ, IsASM A ∧ PmRankLE A r} (Nat.clog 2 (n+1))`
- `conjecture_compare (hn : 1 ≤ n) : clog ≤ ⌈2 * Real.sqrt (n+1) - 2⌉ ∧ (clog = ⌈…⌉ ↔ n ∈ {1,2,3,4,5,8})`
- `n6_min` (least value 3 at n = 6) and `n6_conj` (⌈2√7 − 2⌉ = 4).
`IsASM` is the paper's literal wording (sign entries; each line has a nonzero entry, first and last nonzero are 1,
consecutive nonzeros opposite). `PmRankLE` is Def. 1.1 (B, C have entries in {-1,0,1}; A = BC).
`Nat.clog 2 (n+1)` is the least k with n+1 ≤ 2^k, i.e. ⌈log₂(n+1)⌉.

**Checks that the formal statement means what we say.**
- Definitions are not vacuous: Lean proves two ASMs are ASMs and five non-ASMs are not (entry 2, a zero line,
  a line starting with −1, a line ending with −1, two equal consecutive nonzeros).
- Mutation controls: four deliberately false variants (n = 6 added to the equality set; lower bound n+2 ≤ 2^r;
  merged rows shifted by one; minimum claimed to be clog − 1) are each rejected by Lean.
- Real vs integer arithmetic: B and C have entries in {0,±1}, so BC computed over ℝ equals BC over ℤ.
  Stating the theorem over ℤ loses nothing.
- The lower bound in Lean holds for any integer factorization A = BC (B, C need not be sign matrices).

**Independent computations (different code, different methods).** C exhaustive search over all ASMs, n ≤ 9; numpy
real rank of every ASM, n ≤ 7; doubling construction n ≤ 300; ruler family k ≤ 7; closed-form construction
(the same formulas as the Lean `Amat`, `Bmat`, `Cmat`: y, K, T, B, C match line by line) n ≤ 700, 0 failures.

**Not formalized (stated as a remark, hand proof).** "min real rank = ⌈log₂(n+1)⌉". Upper bound: real rank ≤ ±-rank.
Lower bound: T₀,…,Tₙ (partial column sums) are n+1 distinct 0/1 vectors in the row space of A; a d-dimensional
subspace of ℝⁿ contains at most 2^d 0/1 vectors (it projects injectively onto d coordinates). Conjecture 5.4 is
about ±-rank only, so the disproof does not depend on this remark.

**Possible objections.**
- "Maybe r*± means a maximum": no. Sec 5.2 defines r*±(C_n) = min{rank±(A) : A ∈ C_n}; the Coda says the conjecture
  "asks for the minimum ±-rank".
- "Maybe the conjecture is only asymptotic or for some n": it is stated as an equality with no restriction on n.
  It fails for every n ≥ 1 except 1, 2, 3, 4, 5, 8, and the gap grows (log versus square root).
- "Maybe already disproved": re-searched the web on 2026-12-03 (sign decomposition / ±-rank / ASM,
  corrigendum, counterexample). Nothing found apart from our own record (doi:10.5281/zenodo.24769796).
