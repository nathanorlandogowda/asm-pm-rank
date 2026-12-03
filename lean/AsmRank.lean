import Mathlib

/-!
# A counterexample to Brualdi–Dahl's conjecture on the minimum ±-rank of ASMs

R. A. Brualdi and G. Dahl, *The ±-rank of a (0,±1)-matrix*, Linear Algebra Appl. (2025),
doi:10.1016/j.laa.2025.10.021, Conjecture 5.4:  for every `n`,
`r±*(𝒜ₙ) = ⌈2√(n+1) − 2⌉`, where `r±*(𝒜ₙ)` is the minimum ±-rank of an `n × n`
alternating sign matrix, and `rank± A` is the least `r` with `A = B C`, `B` of size `n × r`,
`C` of size `r × n`, both with entries in `{-1, 0, 1}`.

We exhibit, for `n = 7`, an alternating sign matrix `A₇` and a factorisation `A₇ = B C` with
`B : 7 × 3`, `C : 3 × 7` sign matrices, so `r±*(𝒜₇) ≤ 3`, whereas `⌈2√8 − 2⌉ = 4`.
We do the same for `n = 6`.
ASMs are encoded by the standard equivalent definition: all row and column partial sums lie in
`{0, 1}` and all full row and column sums equal `1`.
-/

namespace AsmRank

open Matrix

/-- All entries lie in `{-1, 0, 1}`. -/
def IsSign {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1

/-- Alternating sign matrix: every row and column partial sum is `0` or `1`, full sums are `1`. -/
def IsASM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i k : Fin n, (∑ j : Fin n with j ≤ k, A i j) = 0 ∨ (∑ j : Fin n with j ≤ k, A i j) = 1) ∧
  (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
  (∀ j k : Fin n, (∑ i : Fin n with i ≤ k, A i j) = 0 ∨ (∑ i : Fin n with i ≤ k, A i j) = 1) ∧
  (∀ j : Fin n, ∑ i : Fin n, A i j = 1)

instance {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Decidable (IsASM A) := by
  unfold IsASM; infer_instance

/-- `rank± A ≤ r`. -/
def PmRankLE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (r : ℕ) : Prop :=
  ∃ (B : Matrix (Fin n) (Fin r) ℤ) (C : Matrix (Fin r) (Fin n) ℤ), IsSign B ∧ IsSign C ∧ A = B * C

/-! ## n = 7 -/

/-- The 7 × 7 "ruler" ASM: `A i c = 1` if `ν₂(i) + ν₂(c) = 2`, `-1` if `> 2`, else `0`. -/
def A7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 1, 0, 0, 0;
     0, 1, 0, -1, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 0;
     1, -1, 1, -1, 1, -1, 1;
     0, 0, 0, 1, 0, 0, 0;
     0, 1, 0, -1, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 0]

def B7 : Matrix (Fin 7) (Fin 3) ℤ :=
  !![1, 0, 0;
     0, 1, 0;
     1, 0, 0;
     0, 0, 1;
     1, 0, 0;
     0, 1, 0;
     1, 0, 0]

def C7 : Matrix (Fin 3) (Fin 7) ℤ :=
  !![0, 0, 0, 1, 0, 0, 0;
     0, 1, 0, -1, 0, 1, 0;
     1, -1, 1, -1, 1, -1, 1]

theorem A7_isASM : IsASM A7 := by decide

theorem A7_factor : A7 = B7 * C7 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem A7_pmRank_le_3 : PmRankLE A7 3 :=
  ⟨B7, C7, by intro i j; fin_cases i <;> fin_cases j <;> simp [B7],
    by intro i j; fin_cases i <;> fin_cases j <;> simp [C7], A7_factor⟩

theorem ceil_n7 : ⌈2 * Real.sqrt (7 + 1) - 2⌉ = (4 : ℤ) := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg _
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  rw [Int.ceil_eq_iff]
  norm_num
  constructor <;> nlinarith

/-- Conjecture 5.4 fails for `n = 7`: some 7 × 7 ASM has ±-rank at most `3 < ⌈2√8 − 2⌉ = 4`. -/
theorem conjecture_5_4_fails_n7 :
    ∃ A : Matrix (Fin 7) (Fin 7) ℤ, IsASM A ∧ ∃ r : ℕ, PmRankLE A r ∧
      (r : ℤ) < ⌈2 * Real.sqrt (7 + 1) - 2⌉ :=
  ⟨A7, A7_isASM, 3, A7_pmRank_le_3, by rw [ceil_n7]; norm_num⟩

/-! ## n = 6 -/

def A6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 1, 0, 0;
     0, 1, 0, -1, 1, 0;
     0, 0, 0, 1, 0, 0;
     1, -1, 1, 0, -1, 1;
     0, 1, 0, -1, 1, 0;
     0, 0, 0, 1, 0, 0]

def B6 : Matrix (Fin 6) (Fin 3) ℤ :=
  !![1, 0, 0;
     0, 1, 0;
     1, 0, 0;
     0, 0, 1;
     0, 1, 0;
     1, 0, 0]

def C6 : Matrix (Fin 3) (Fin 6) ℤ :=
  !![0, 0, 0, 1, 0, 0;
     0, 1, 0, -1, 1, 0;
     1, -1, 1, 0, -1, 1]

theorem A6_isASM : IsASM A6 := by decide

theorem A6_factor : A6 = B6 * C6 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem ceil_n6 : ⌈2 * Real.sqrt (6 + 1) - 2⌉ = (4 : ℤ) := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 7 := Real.sqrt_nonneg _
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  rw [Int.ceil_eq_iff]
  norm_num
  constructor <;> nlinarith

theorem conjecture_5_4_fails_n6 :
    ∃ A : Matrix (Fin 6) (Fin 6) ℤ, IsASM A ∧ ∃ r : ℕ, PmRankLE A r ∧
      (r : ℤ) < ⌈2 * Real.sqrt (6 + 1) - 2⌉ :=
  ⟨A6, A6_isASM, 3, ⟨B6, C6, by intro i j; fin_cases i <;> fin_cases j <;> simp [B6],
    by intro i j; fin_cases i <;> fin_cases j <;> simp [C6], A6_factor⟩, by rw [ceil_n6]; norm_num⟩

end AsmRank

#print axioms AsmRank.conjecture_5_4_fails_n7
#print axioms AsmRank.conjecture_5_4_fails_n6
