import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# The minimum ±-rank of an `n × n` alternating sign matrix is `⌈log₂(n+1)⌉`

R. A. Brualdi and G. Dahl, *The ±-rank of a (0,±1)-matrix*, Linear Algebra Appl. 730 (2026)
318–343, doi:10.1016/j.laa.2025.10.021, define (Definition 1.1) the ±-rank of a real matrix `A` as the least `r` with `A = B C`,
`B` an `m × r` and `C` an `r × n` `(0,±1)`-matrix, and (Conjecture 5.4) conjecture that the least
±-rank of an `n × n` alternating sign matrix is `⌈2√(n+1) − 2⌉`.

This file proves, with no `sorry` and only the standard axioms:

* `AsmPm.min_pm_rank` : for `n ≥ 1` the least such `r` is `Nat.clog 2 (n + 1) = ⌈log₂(n+1)⌉`
  (lower bound: `AsmPm.lower_bound`, valid for any integer factorization; upper bound: an explicit
  ASM `AsmPm.Amat` with an explicit factorization `AsmPm.factor`);
* `AsmPm.conjecture_compare` : `⌈log₂(n+1)⌉ ≤ ⌈2√(n+1) − 2⌉`, with equality exactly for
  `n ∈ {1, 2, 3, 4, 5, 8}`. So Conjecture 5.4 fails for every other `n ≥ 1`.

The definitions `IsASM` and `PmRankLE` below are the literal statements from the paper.
-/

open Finset

namespace AsmPm

/-! ## Lines: the literal "alternating" condition versus partial sums -/

/-- `S g k = g 0 + ⋯ + g (k-1)`. -/
def S (g : ℕ → ℤ) (k : ℕ) : ℤ := ∑ j ∈ range k, g j

lemma S_succ (g : ℕ → ℤ) (k : ℕ) : S g (k + 1) = S g k + g k := by
  simp [S, sum_range_succ]

lemma S_zero (g : ℕ → ℤ) : S g 0 = 0 := by simp [S]

lemma S_const (g : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) (hz : ∀ m, a ≤ m → m < b → g m = 0) :
    S g b = S g a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [S_succ, hz b hab (Nat.lt_succ_self b), add_zero]
    exact ih (fun m h1 h2 => hz m h1 (by omega))

/-- Nonzero entries of `g` on `[0, n)` alternate in sign, beginning and ending with `1`. -/
structure AltN (n : ℕ) (g : ℕ → ℤ) : Prop where
  ne : ∃ j < n, g j ≠ 0
  first : ∀ j < n, g j ≠ 0 → (∀ j' < j, g j' = 0) → g j = 1
  last : ∀ j < n, g j ≠ 0 → (∀ j', j < j' → j' < n → g j' = 0) → g j = 1
  alt : ∀ j j', j < j' → j' < n → g j ≠ 0 → g j' ≠ 0 →
    (∀ m, j < m → m < j' → g m = 0) → g j' = - g j

/-- All partial sums are `0` or `1` and the full sum is `1`. -/
def PSN (n : ℕ) (g : ℕ → ℤ) : Prop := (∀ k ≤ n, S g k = 0 ∨ S g k = 1) ∧ S g n = 1

def SignN (n : ℕ) (g : ℕ → ℤ) : Prop := ∀ j < n, g j = -1 ∨ g j = 0 ∨ g j = 1

lemma alt_of_ps {n : ℕ} {g : ℕ → ℤ} (hs : SignN n g) (hp : PSN n g) : AltN n g := by
  obtain ⟨h01, hn⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h := S_const g (Nat.zero_le n) (fun m _ hm => hc m hm)
    rw [S_zero] at h
    rw [h] at hn
    exact absurd hn (by norm_num)
  · intro j hj hne hz
    have h0 := S_const g (Nat.zero_le j) (fun m _ hm => hz m hm)
    rw [S_zero] at h0
    have h1 := h01 (j + 1) hj
    rw [S_succ, h0] at h1
    omega
  · intro j hj hne hz
    have h0 := S_const g (Nat.succ_le_of_lt hj) (fun m h1 h2 => hz m (by omega) h2)
    rw [S_succ] at h0
    have h2 := h01 j hj.le
    have h3 := hs j hj
    omega
  · intro j j' hjj' hj' hne hne' hz
    have h0 := S_const g (Nat.succ_le_of_lt hjj') (fun m h1 h2 => hz m (by omega) h2)
    rw [S_succ] at h0
    have e1 := h01 j (by omega)
    have e2 := h01 (j + 1) (by omega)
    have e3 := h01 (j' + 1) (by omega)
    rw [S_succ] at e2 e3
    have s1 := hs j (by omega)
    have s2 := hs j' hj'
    omega

lemma exists_last {g : ℕ → ℤ} {k : ℕ} (h : ∃ j < k, g j ≠ 0) :
    ∃ j < k, g j ≠ 0 ∧ ∀ m, j < m → m < k → g m = 0 := by
  induction k with
  | zero => obtain ⟨j, hj, _⟩ := h; omega
  | succ k ih =>
    by_cases hk : g k = 0
    · obtain ⟨j, hj, hne⟩ := h
      have hjk : j < k := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact h
        · subst h; exact absurd hk hne
      obtain ⟨j0, hj0, hne0, hz⟩ := ih ⟨j, hjk, hne⟩
      refine ⟨j0, by omega, hne0, fun m h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
      · exact hz m h1 h
      · subst h; exact hk
    · exact ⟨k, Nat.lt_succ_self k, hk, fun m h1 h2 => by omega⟩

lemma ps_of_alt {n : ℕ} {g : ℕ → ℤ} (hs : SignN n g) (ha : AltN n g) : PSN n g := by
  -- invariant: the partial sum up to `k` is `1` iff the last nonzero entry before `k` is `1`
  have inv : ∀ k ≤ n, ∀ j < k, g j ≠ 0 → (∀ m, j < m → m < k → g m = 0) →
      S g k = if g j = 1 then 1 else 0 := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj hne hz
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | hjk
      · -- `g k = 0`
        have hgk : g k = 0 := hz k hjk (Nat.lt_succ_self k)
        rw [S_succ, hgk, add_zero]
        exact ih (by omega) j hjk hne (fun m h1 h2 => hz m h1 (by omega))
      · subst hjk
        rw [S_succ]
        by_cases hprev : ∃ j0 < j, g j0 ≠ 0
        · obtain ⟨j0, hj0, hne0, hz0⟩ := exists_last hprev
          have hS := ih (by omega) j0 hj0 hne0 hz0
          have hal := ha.alt j0 j hj0 (by omega) hne0 hne hz0
          have s0 := hs j0 (by omega)
          rw [hS]
          split_ifs <;> omega
        · push Not at hprev
          have h0 := S_const g (Nat.zero_le j) (fun m _ hm => hprev m hm)
          rw [S_zero] at h0
          have h1 := ha.first j (by omega) hne hprev
          rw [h0, h1]
          simp
  have val : ∀ k ≤ n, S g k = 0 ∨ S g k = 1 := by
    intro k hk
    by_cases hprev : ∃ j < k, g j ≠ 0
    · obtain ⟨j, hj, hne, hz⟩ := exists_last hprev
      rw [inv k hk j hj hne hz]
      split_ifs <;> simp
    · push Not at hprev
      left
      have h0 := S_const g (Nat.zero_le k) (fun m _ hm => hprev m hm)
      rw [h0, S_zero]
  refine ⟨val, ?_⟩
  obtain ⟨j, hj, hne, hz⟩ := exists_last ha.ne
  rw [inv n le_rfl j hj hne hz, ha.last j hj hne (fun j' h1 h2 => hz j' h1 h2)]
  simp

theorem alt_iff_ps {n : ℕ} {g : ℕ → ℤ} (hs : SignN n g) : AltN n g ↔ PSN n g :=
  ⟨ps_of_alt hs, alt_of_ps hs⟩

/-! ## The definitions of Brualdi and Dahl, stated literally -/

/-- All entries lie in `{-1, 0, 1}`. -/
def IsSign {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1

/-- "Ignoring 0s, the 1s and −1s alternate, beginning and ending with a 1" for one line `f`:
the line has a nonzero entry, its first and last nonzero entries are `1`, and any two
consecutive nonzero entries have opposite signs. -/
def LineAlt {n : ℕ} (f : Fin n → ℤ) : Prop :=
  (∃ j, f j ≠ 0) ∧
  (∀ j, f j ≠ 0 → (∀ j', j' < j → f j' = 0) → f j = 1) ∧
  (∀ j, f j ≠ 0 → (∀ j', j < j' → f j' = 0) → f j = 1) ∧
  (∀ j j', j < j' → f j ≠ 0 → f j' ≠ 0 → (∀ m, j < m → m < j' → f m = 0) → f j' = -f j)

/-- Brualdi–Dahl, Section 5: an ASM is an `n × n` `(0,±1)`-matrix such that, ignoring 0s, the
1s and −1s in each row and column alternate, beginning and ending with a 1. -/
def IsASM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsSign A ∧ (∀ i, LineAlt (A i)) ∧ (∀ j, LineAlt (fun i => A i j))

/-- Brualdi–Dahl, Definition 1.1: `A = B C` with `B` an `m × r` and `C` an `r × n`
`(0,±1)`-matrix. (`rank± A` is the least such `r`.) -/
def PmRankLE {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (r : ℕ) : Prop :=
  ∃ (B : Matrix (Fin m) (Fin r) ℤ) (C : Matrix (Fin r) (Fin n) ℤ),
    IsSign B ∧ IsSign C ∧ A = B * C

/-! ## From `Fin n` to `ℕ` -/

/-- extend a line by zeros -/
def ext {n : ℕ} (f : Fin n → ℤ) : ℕ → ℤ := fun j => if h : j < n then f ⟨j, h⟩ else 0

@[simp] lemma ext_val {n : ℕ} (f : Fin n → ℤ) (j : Fin n) : ext f j.val = f j := by
  simp [ext, j.isLt]

lemma ext_of_lt {n : ℕ} (f : Fin n → ℤ) {j : ℕ} (h : j < n) : ext f j = f ⟨j, h⟩ := by
  simp [ext, h]

lemma lineAlt_iff {n : ℕ} (f : Fin n → ℤ) : LineAlt f ↔ AltN n (ext f) := by
  constructor
  · rintro ⟨⟨j0, h0⟩, hf, hl, ha⟩
    refine ⟨⟨j0.val, j0.isLt, by simpa using h0⟩, ?_, ?_, ?_⟩
    · intro j hj hne hz
      rw [ext_of_lt f hj] at hne ⊢
      exact hf ⟨j, hj⟩ hne (fun j' hj' => by
        have := hz j'.val hj'
        rwa [ext_val] at this)
    · intro j hj hne hz
      rw [ext_of_lt f hj] at hne ⊢
      exact hl ⟨j, hj⟩ hne (fun j' hj' => by
        have := hz j'.val hj' j'.isLt
        rwa [ext_val] at this)
    · intro j j' hjj' hj' hne hne' hz
      rw [ext_of_lt f (j := j) (by omega)] at hne ⊢
      rw [ext_of_lt f (j := j') hj'] at hne' ⊢
      exact ha ⟨j, by omega⟩ ⟨j', hj'⟩ hjj' hne hne' (fun m h1 h2 => by
        have := hz m.val h1 h2
        rwa [ext_val] at this)
  · rintro ⟨⟨j0, hj0, h0⟩, hf, hl, ha⟩
    refine ⟨⟨⟨j0, hj0⟩, by rwa [ext_of_lt f hj0] at h0⟩, ?_, ?_, ?_⟩
    · intro j hne hz
      have := hf j.val j.isLt (by rwa [ext_val]) (fun j' hj' => by
        rw [ext_of_lt f (by omega)]
        exact hz ⟨j', by omega⟩ hj')
      rwa [ext_val] at this
    · intro j hne hz
      have := hl j.val j.isLt (by rwa [ext_val]) (fun j' hj' hj'n => by
        rw [ext_of_lt f hj'n]
        exact hz ⟨j', hj'n⟩ hj')
      rwa [ext_val] at this
    · intro j j' hjj' hne hne' hz
      have := ha j.val j'.val hjj' j'.isLt (by rwa [ext_val]) (by rwa [ext_val])
        (fun m h1 h2 => by
          rw [ext_of_lt f (by omega)]
          exact hz ⟨m, by omega⟩ h1 h2)
      rwa [ext_val, ext_val] at this

lemma signN_ext {n : ℕ} (f : Fin n → ℤ) (hf : ∀ j, f j = -1 ∨ f j = 0 ∨ f j = 1) :
    SignN n (ext f) := by
  intro j hj
  rw [ext_of_lt f hj]
  exact hf _

lemma S_ext_full {n : ℕ} (f : Fin n → ℤ) : S (ext f) n = ∑ j, f j := by
  unfold S
  rw [← Fin.sum_univ_eq_sum_range (ext f) n]
  simp

/-! ## Lower bound: every factorization `A = B C` of an `n × n` ASM over `ℤ` has `n + 1 ≤ 2 ^ r` -/

theorem lower_bound {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsASM A)
    (B : Matrix (Fin n) (Fin r) ℤ) (C : Matrix (Fin r) (Fin n) ℤ) (hBC : A = B * C) :
    n + 1 ≤ 2 ^ r := by
  obtain ⟨hs, hrow, hcol⟩ := hA
  -- partial column sums `T i c = A 0 c + ⋯ + A (i-1) c`
  let T : ℕ → Fin n → ℤ := fun i c => S (ext (fun r => A r c)) i
  have hcolPS : ∀ c, PSN n (ext (fun r => A r c)) := fun c =>
    ps_of_alt (signN_ext _ (fun i => hs i c)) ((lineAlt_iff _).1 (hcol c))
  have hrowPS : ∀ i, PSN n (ext (A i)) := fun i =>
    ps_of_alt (signN_ext _ (fun j => hs i j)) ((lineAlt_iff _).1 (hrow i))
  have hT01 : ∀ i ≤ n, ∀ c, T i c = 0 ∨ T i c = 1 := fun i hi c => (hcolPS c).1 i hi
  have hrowsum : ∀ i : Fin n, ∑ c, A i c = 1 := fun i => by
    rw [← S_ext_full]; exact (hrowPS i).2
  have hTsum : ∀ i ≤ n, ∑ c, T i c = i := by
    intro i hi
    simp only [T, S]
    rw [Finset.sum_comm]
    have : ∀ m ∈ range i, ∑ c : Fin n, ext (fun r => A r c) m = 1 := by
      intro m hm
      have hmn : m < n := by simp at hm; omega
      simp only [ext_of_lt _ hmn]
      exact hrowsum ⟨m, hmn⟩
    rw [Finset.sum_congr rfl this]
    simp
  -- the parity vector of the partial row sums of `B`
  let E : Fin (n + 1) → (Fin r → ZMod 2) := fun i s => ((S (ext (fun r' => B r' s)) i : ℤ) : ZMod 2)
  have hTE : ∀ i : Fin (n + 1), ∀ c, ((T i c : ℤ) : ZMod 2) = ∑ s, E i s * ((C s c : ℤ) : ZMod 2) := by
    intro i c
    have hi : i.val ≤ n := Nat.lt_succ_iff.1 i.isLt
    have key : T i c = ∑ s, S (ext (fun r' => B r' s)) i * C s c := by
      simp only [T, S]
      have : ∀ m ∈ range i.val, ext (fun r => A r c) m = ∑ s, ext (fun r' => B r' s) m * C s c := by
        intro m hm
        have hmn : m < n := by simp at hm; omega
        simp only [ext_of_lt _ hmn, hBC, Matrix.mul_apply]
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      simp only [Finset.sum_mul]
    rw [key]
    push_cast
    rfl
  have hinj : Function.Injective E := by
    intro i i' h
    have hi : i.val ≤ n := Nat.lt_succ_iff.1 i.isLt
    have hi' : i'.val ≤ n := Nat.lt_succ_iff.1 i'.isLt
    have hc : ∀ c, T i c = T i' c := by
      intro c
      have h2 : ((T i c : ℤ) : ZMod 2) = ((T i' c : ℤ) : ZMod 2) := by rw [hTE, hTE, h]
      rcases hT01 i hi c with a | a <;> rcases hT01 i' hi' c with b | b <;>
        simp only [a, b] at h2 ⊢ <;> revert h2 <;> decide
    have := (hTsum i hi).symm.trans ((Finset.sum_congr rfl (fun c _ => hc c)).trans (hTsum i' hi'))
    exact Fin.ext (by exact_mod_cast this)
  have := Fintype.card_le_of_injective E hinj
  simpa [Fintype.card_fun, ZMod.card] using this

/-- Lower bound on the ±-rank: `⌈log₂(n+1)⌉ ≤ r` whenever an `n × n` ASM has a sign
factorization of size `r` (in fact any integer factorization). -/
theorem pmRank_lower {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsASM A)
    (h : PmRankLE A r) : Nat.clog 2 (n + 1) ≤ r := by
  obtain ⟨B, C, -, -, hBC⟩ := h
  exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (lower_bound A hA B C hBC)

end AsmPm

namespace AsmPm

/-! ## Arithmetic of the ruler matrix -/

/-- the 2-adic valuation -/
noncomputable def nu (c : ℕ) : ℕ := multiplicity 2 c

lemma two_pow_dvd_iff {c a : ℕ} (hc : c ≠ 0) : 2 ^ a ∣ c ↔ a ≤ nu c :=
  Nat.pow_dvd_iff_le_multiplicity (by norm_num) hc

lemma nu_lt {c k : ℕ} (hc : c ≠ 0) (hck : c < 2 ^ k) : nu c < k := by
  by_contra h
  push Not at h
  have h1 : 2 ^ k ∣ c := (two_pow_dvd_iff hc).2 h
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hc) h1
  omega

lemma nu_odd {c : ℕ} (hc : c % 2 = 1) : nu c = 0 := by
  have hc0 : c ≠ 0 := by omega
  by_contra h
  have h1 : 2 ^ 1 ∣ c := (two_pow_dvd_iff hc0).2 (by omega)
  omega

lemma nu_even {c : ℕ} (hc0 : c ≠ 0) (hc : c % 2 = 0) : 1 ≤ nu c :=
  (two_pow_dvd_iff hc0).1 (by simpa using Nat.dvd_of_mod_eq_zero hc)

/-- difference of the `t`-th binary digits of `x` and `x - 1` -/
lemma bit_diff {x t : ℕ} (hx : 1 ≤ x) :
    ((x / 2 ^ t % 2 : ℕ) : ℤ) - (((x - 1) / 2 ^ t % 2 : ℕ) : ℤ) =
      if t = nu x then 1 else if t < nu x then -1 else 0 := by
  have hx0 : x ≠ 0 := by omega
  have hP : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  by_cases ht : t ≤ nu x
  · obtain ⟨q, hq⟩ : 2 ^ t ∣ x := (two_pow_dvd_iff hx0).2 ht
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h, mul_zero] at hq; omega
      · exact h
    have hd1 : x / 2 ^ t = q := by rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
    have e : (q - 1) * 2 ^ t + 2 ^ t = q * 2 ^ t := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
    have e2 : x = q * 2 ^ t := by rw [hq, mul_comm]
    have hd2 : (x - 1) / 2 ^ t = q - 1 := by
      apply Nat.div_eq_of_lt_le
      · generalize (q - 1) * 2 ^ t = Y at e ⊢
        generalize q * 2 ^ t = X at e e2
        generalize 2 ^ t = P at hP e
        omega
      · rw [Nat.sub_add_cancel hq1]
        generalize q * 2 ^ t = X at e2 ⊢
        omega
    have hpar : 2 ∣ q ↔ t < nu x := by
      have h1' : 2 ^ (t + 1) ∣ x ↔ 2 ∣ q := by
        rw [hq, pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)]
      rw [← h1', two_pow_dvd_iff hx0]; omega
    rw [hd1, hd2]
    by_cases hlt : t < nu x
    · have h2 : q % 2 = 0 := Nat.mod_eq_zero_of_dvd (hpar.2 hlt)
      rw [if_neg (by omega), if_pos hlt]
      omega
    · have h2 : q % 2 = 1 := by
        have := mt hpar.1 hlt
        omega
      rw [if_pos (by omega)]
      omega
  · have hnd : ¬ 2 ^ t ∣ x := fun h => ht ((two_pow_dvd_iff hx0).1 h)
    have h := @Nat.succ_div (x - 1) (2 ^ t)
    rw [Nat.sub_add_cancel hx, if_neg hnd, add_zero] at h
    rw [h, if_neg (by omega), if_neg (by omega)]
    simp

/-- partial sums of a row of the ruler matrix (written with divisibility) -/
lemma ruler_partial (a c : ℕ) :
    ∑ c' ∈ range (c + 1), (if 1 ≤ c' then
        ((if 2 ^ a ∣ c' then 1 else 0) - 2 * (if 2 ^ (a + 1) ∣ c' then 1 else 0) : ℤ) else 0) =
      ((c / 2 ^ a : ℕ) : ℤ) - 2 * ((c / 2 ^ (a + 1) : ℕ) : ℤ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ, ih, @Nat.succ_div c (2 ^ a), @Nat.succ_div c (2 ^ (a + 1)),
      if_pos (show 1 ≤ c + 1 by omega)]
    split_ifs <;> push_cast <;> ring

lemma half (c a : ℕ) :
    ((c / 2 ^ a : ℕ) : ℤ) - 2 * ((c / 2 ^ (a + 1) : ℕ) : ℤ) = ((c / 2 ^ a % 2 : ℕ) : ℤ) := by
  have : c / 2 ^ (a + 1) = c / 2 ^ a / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [this]
  generalize c / 2 ^ a = q
  omega

lemma bit_top {k t : ℕ} (ht : t < k) : (2 ^ k - 1) / 2 ^ t % 2 = 1 := by
  have h := Nat.testBit_two_pow_sub_one k t
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  simpa [ht] using h

end AsmPm

namespace AsmPm

/-! ## The construction: the ruler matrix with rows `h, …, h+d` merged and `d` odd columns removed -/

/-- `k = ⌈log₂(n+1)⌉` -/
def kk (n : ℕ) : ℕ := Nat.clog 2 (n + 1)
def hh (n : ℕ) : ℕ := 2 ^ (kk n - 1)
def NN (n : ℕ) : ℕ := 2 * hh n - 1
def dd (n : ℕ) : ℕ := NN n - n

structure Facts (n : ℕ) : Prop where
  k1 : 1 ≤ kk n
  h1 : 1 ≤ hh n
  hn : hh n ≤ n
  nN : n ≤ NN n
  pk : 2 ^ kk n = 2 * hh n

lemma facts {n : ℕ} (hn : 1 ≤ n) : Facts n := by
  have k1 : 1 ≤ kk n := by
    have := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num) (x := n + 1) (y := 0)).2 (by simp; omega)
    unfold kk; omega
  have pk : 2 ^ kk n = 2 * hh n := by
    unfold hh
    rw [← pow_succ']
    congr 1
    omega
  have h1 : 1 ≤ hh n := Nat.one_le_two_pow
  have hle : hh n ≤ n := by
    have := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num) (x := n + 1) (y := kk n - 1)).1
      (by unfold kk at k1 ⊢; omega)
    unfold hh; omega
  have nN : n ≤ NN n := by
    have : n + 1 ≤ 2 ^ kk n := Nat.le_pow_clog (by norm_num) _
    unfold NN; omega
  exact ⟨k1, h1, hle, nN, pk⟩

lemma NN_eq {n : ℕ} (F : Facts n) : NN n = 2 ^ kk n - 1 := by
  unfold NN; rw [F.pk]

/-- the column partial sums of the ruler matrix: the `(k-1-ν(c))`-th binary digit of `x` -/
noncomputable def T (n x c : ℕ) : ℤ := ((x / 2 ^ (kk n - 1 - nu c) % 2 : ℕ) : ℤ)

/-- row `m` of the new matrix is the step from virtual row `y m` to `y (m+1)` -/
def y (n m : ℕ) : ℕ := if m < hh n then m else m + dd n

noncomputable def step (n m c : ℕ) : ℤ := T n (y n (m + 1)) c - T n (y n m) c

def inQ (n c : ℕ) : Prop := c % 2 = 0 ∧ dd n / 2 ^ (kk n - 1 - nu c) % 2 = 0

noncomputable instance (n : ℕ) : DecidablePred (inQ n) := fun _ => Classical.dec _

/-- the kept columns: all even columns, column `1`, and `q + 1` for every `q ∈ Q` -/
noncomputable def Kset (n : ℕ) : Finset ℕ :=
  (Icc 1 (NN n)).filter (fun c => c % 2 = 0 ∨ c = 1 ∨ (2 ≤ c ∧ inQ n (c - 1)))

lemma mem_K {n c : ℕ} : c ∈ Kset n ↔
    (1 ≤ c ∧ c ≤ NN n) ∧ (c % 2 = 0 ∨ c = 1 ∨ (2 ≤ c ∧ inQ n (c - 1))) := by
  simp [Kset]

lemma T_mem (n x c : ℕ) : T n x c = 0 ∨ T n x c = 1 := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (kk n - 1 - nu c)) with h | h <;> simp [h]

lemma T_zero (n c : ℕ) : T n 0 c = 0 := by simp [T]

lemma T_top {n : ℕ} (F : Facts n) (c : ℕ) : T n (NN n) c = 1 := by
  unfold T
  rw [NN_eq F, bit_top (by have := F.k1; omega)]
  simp

lemma y_zero {n : ℕ} (F : Facts n) : y n 0 = 0 := by
  have := F.h1; simp [y]; omega

lemma y_n {n : ℕ} (F : Facts n) : y n n = NN n := by
  have := F.hn; have := F.nN
  simp only [y, if_neg (show ¬ n < hh n by omega)]
  unfold dd; omega

lemma nu_le {n c : ℕ} (F : Facts n) (hc1 : 1 ≤ c) (hcN : c ≤ NN n) : nu c ≤ kk n - 1 := by
  have := nu_lt (c := c) (k := kk n) (by omega) (by rw [NN_eq F] at hcN; have := F.pk; omega)
  omega

/-- entries of an ordinary row (step `x - 1 → x`) of the ruler matrix -/
lemma ord_entry {n x c : ℕ} (F : Facts n) (hx1 : 1 ≤ x) (hxN : x ≤ NN n) (hc1 : 1 ≤ c)
    (hcN : c ≤ NN n) :
    T n x c - T n (x - 1) c =
      (if 2 ^ (kk n - 1 - nu x) ∣ c then 1 else 0) -
        2 * (if 2 ^ (kk n - 1 - nu x + 1) ∣ c then 1 else 0) := by
  unfold T
  rw [bit_diff hx1]
  have hc := nu_le F hc1 hcN
  have hx := nu_le F hx1 hxN
  simp only [two_pow_dvd_iff (show c ≠ 0 by omega)]
  split_ifs <;> omega

lemma eq_hh_of_dvd {n x : ℕ} (F : Facts n) (hx1 : 1 ≤ x) (hxN : x ≤ NN n)
    (hd : 2 ^ (kk n - 1) ∣ x) : x = hh n := by
  obtain ⟨q, hq⟩ := hd
  change x = hh n * q at hq
  have hN : NN n = 2 * hh n - 1 := rfl
  have h1 := F.h1
  have hq2 : q < 2 := by
    by_contra h
    push Not at h
    have : hh n * 2 ≤ hh n * q := Nat.mul_le_mul_left _ h
    omega
  interval_cases q
  · omega
  · omega

lemma ord_odd_zero {n x c : ℕ} (F : Facts n) (hx1 : 1 ≤ x) (hxN : x ≤ NN n) (hxh : x ≠ hh n)
    (hc : c % 2 = 1) :
    (if 2 ^ (kk n - 1 - nu x) ∣ c then (1 : ℤ) else 0) -
        2 * (if 2 ^ (kk n - 1 - nu x + 1) ∣ c then 1 else 0) = 0 := by
  have hx := nu_le F hx1 hxN
  have ha : 1 ≤ kk n - 1 - nu x := by
    by_contra h
    apply hxh
    apply eq_hh_of_dvd F hx1 hxN
    exact (two_pow_dvd_iff (by omega)).2 (by omega)
  have h1 : ¬ 2 ^ (kk n - 1 - nu x) ∣ c := fun h =>
    absurd (Nat.dvd_trans (dvd_pow_self 2 (by omega)) h) (by omega)
  have h2 : ¬ 2 ^ (kk n - 1 - nu x + 1) ∣ c := fun h =>
    absurd (Nat.dvd_trans (dvd_pow_self 2 (by omega)) h) (by omega)
  simp [h1, h2]

lemma zero_not_mem_K (n : ℕ) : 0 ∉ Kset n := by simp [mem_K]

/-- partial sums of an ordinary row of the new matrix -/
lemma ord_partial {n x : ℕ} (F : Facts n) (hx1 : 1 ≤ x) (hxN : x ≤ NN n) (hxh : x ≠ hh n)
    (c : ℕ) (hcN : c ≤ NN n) :
    ∑ c' ∈ range (c + 1), (if c' ∈ Kset n then T n x c' - T n (x - 1) c' else 0) =
      ((c / 2 ^ (kk n - 1 - nu x) % 2 : ℕ) : ℤ) := by
  rw [← half, ← ruler_partial]
  apply Finset.sum_congr rfl
  intro c' hc'
  have hc'c : c' ≤ c := by simp at hc'; omega
  by_cases h0 : c' = 0
  · subst h0; simp [zero_not_mem_K]
  · rw [if_pos (show 1 ≤ c' by omega)]
    by_cases hK : c' ∈ Kset n
    · rw [if_pos hK, ord_entry F hx1 hxN (by omega) (by omega)]
    · rw [if_neg hK, ord_odd_zero F hx1 hxN hxh]
      rw [mem_K] at hK
      omega

/-- entries of the merged row (step `h - 1 → h + d`) -/
lemma merged_odd {n c : ℕ} (F : Facts n) (hc : c % 2 = 1) :
    T n (hh n + dd n) c - T n (hh n - 1) c = 1 := by
  have h1 := F.h1; have hn := F.hn; have hN := F.nN
  have hdd : dd n < hh n := by unfold dd NN at *; omega
  unfold T
  rw [nu_odd hc, Nat.sub_zero]
  change (((hh n + dd n) / hh n % 2 : ℕ) : ℤ) - (((hh n - 1) / hh n % 2 : ℕ) : ℤ) = 1
  rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), Nat.div_eq_of_lt (by omega)]
  simp

lemma div_aux {e P d : ℕ} (he : 0 < e) (hP : P % 2 = 0) (hP1 : 1 ≤ P) :
    (e * P + d) / e % 2 = d / e % 2 ∧ (e * P - 1) / e % 2 = 1 := by
  constructor
  · rw [Nat.mul_add_div he]; omega
  · have e1 : (P - 1) * e + e = e * P := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hP1, mul_comm]
    have e2 : 1 ≤ e * P := Nat.mul_pos he hP1
    have : (e * P - 1) / e = P - 1 := by
      apply Nat.div_eq_of_lt_le
      · have h3 : (P - 1) * e < e * P := by omega
        omega
      · rw [Nat.sub_add_cancel hP1, mul_comm P e]
        omega
    rw [this]; omega

lemma merged_even {n c : ℕ} (F : Facts n) (hc1 : 1 ≤ c) (hcN : c ≤ NN n) (hc : c % 2 = 0) :
    T n (hh n + dd n) c - T n (hh n - 1) c = if inQ n c then -1 else 0 := by
  have hν1 : 1 ≤ nu c := nu_even (by omega) hc
  have hν := nu_le F hc1 hcN
  have hk := F.k1
  have hsplit : hh n = 2 ^ (kk n - 1 - nu c) * 2 ^ nu c := by
    unfold hh; rw [← pow_add]; congr 1; omega
  have hP : 2 ^ nu c % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  obtain ⟨h1, h2⟩ := div_aux (e := 2 ^ (kk n - 1 - nu c)) (d := dd n) (by positivity) hP
    Nat.one_le_two_pow
  by_cases hq : inQ n c
  · rw [if_pos hq]
    have hq2 := hq.2
    unfold T
    rw [hsplit, h1, h2, hq2]
    simp
  · rw [if_neg hq]
    have hq2 : dd n / 2 ^ (kk n - 1 - nu c) % 2 = 1 := by
      unfold inQ at hq
      generalize dd n / 2 ^ (kk n - 1 - nu c) = D at hq ⊢
      omega
    unfold T
    rw [hsplit, h1, h2, hq2]
    simp

lemma inQ_even {n c : ℕ} (h : inQ n c) : c % 2 = 0 := h.1

/-- partial sums of the merged row -/
lemma merged_partial {n : ℕ} (F : Facts n) (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ NN n) :
    ∑ c' ∈ range (c + 1),
        (if c' ∈ Kset n then T n (hh n + dd n) c' - T n (hh n - 1) c' else 0) =
      if inQ n c then 0 else 1 := by
  induction c, hc1 using Nat.le_induction with
  | base =>
    have h1K : 1 ∈ Kset n := by
      rw [mem_K]; have := F.h1; unfold NN; omega
    rw [sum_range_succ, sum_range_one, if_neg (zero_not_mem_K n), if_pos h1K,
      merged_odd F (by norm_num), if_neg (fun h => by have := inQ_even h; omega)]
    simp
  | succ c hc ih =>
    rw [sum_range_succ, ih (by omega)]
    by_cases hpar : (c + 1) % 2 = 0
    · have hK : c + 1 ∈ Kset n := by rw [mem_K]; omega
      rw [if_pos hK, merged_even F (by omega) hcN hpar,
        if_neg (show ¬ inQ n c from fun h => by have := inQ_even h; omega)]
      split_ifs <;> simp
    · have hodd : (c + 1) % 2 = 1 := by omega
      rw [merged_odd F hodd, if_neg (show ¬ inQ n (c + 1) from fun h => by have := inQ_even h; omega)]
      by_cases hq : inQ n c
      · have hK : c + 1 ∈ Kset n := by
          rw [mem_K]; refine ⟨by omega, Or.inr (Or.inr ⟨by omega, by simpa using hq⟩)⟩
        rw [if_pos hq, if_pos hK]; simp
      · have hK : c + 1 ∉ Kset n := by
          rw [mem_K]; intro h
          rcases h.2 with h2 | h2 | h2
          · omega
          · omega
          · exact hq (by simpa using h2.2)
        rw [if_neg hq, if_neg hK]; simp

/-! ### Rows of the new matrix -/

noncomputable def P (n m b : ℕ) : ℤ := ∑ c ∈ range b, (if c ∈ Kset n then step n m c else 0)

lemma row_cases {n m : ℕ} (F : Facts n) (hm : m < n) :
    (∃ x, 1 ≤ x ∧ x ≤ NN n ∧ x ≠ hh n ∧ y n (m + 1) = x ∧ y n m = x - 1) ∨
      (y n (m + 1) = hh n + dd n ∧ y n m = hh n - 1) := by
  have := F.hn; have := F.nN; have := F.h1
  unfold y
  by_cases h1 : m + 1 < hh n
  · left; exact ⟨m + 1, by omega, by omega, by omega, by simp [h1], by simp [show m < hh n by omega]⟩
  · by_cases h2 : m + 1 = hh n
    · right; simp [h2, show m < hh n by omega]; omega
    · left
      refine ⟨m + 1 + dd n, by omega, by unfold dd; omega, by omega, by simp [h1], ?_⟩
      simp [show ¬ m < hh n by omega]

lemma P_mem {n m : ℕ} (F : Facts n) (hm : m < n) (b : ℕ) (hb : b ≤ NN n + 1) :
    P n m b = 0 ∨ P n m b = 1 := by
  rcases Nat.eq_zero_or_pos b with h0 | hpos
  · subst h0; simp [P]
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  unfold P step
  rcases row_cases F hm with ⟨x, hx1, hxN, hxh, e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2, ord_partial F hx1 hxN hxh c (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ (kk n - 1 - nu x)) with h | h <;> simp [h]
  · rw [e1, e2]
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · subst hc0; simp [zero_not_mem_K]
    · rw [merged_partial F c hc0 (by omega)]
      split_ifs <;> simp

lemma P_top {n m : ℕ} (F : Facts n) (hm : m < n) : P n m (NN n + 1) = 1 := by
  have hNodd : NN n % 2 = 1 := by have := F.h1; unfold NN; omega
  have hN1 : 1 ≤ NN n := by have := F.h1; unfold NN; omega
  unfold P step
  rcases row_cases F hm with ⟨x, hx1, hxN, hxh, e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2, ord_partial F hx1 hxN hxh (NN n) le_rfl, NN_eq F,
      bit_top (by have := F.k1; omega)]
    simp
  · rw [e1, e2, merged_partial F (NN n) hN1 le_rfl,
      if_neg (fun h => by have := inQ_even h; omega)]

lemma sumK (n : ℕ) (f : ℕ → ℤ) :
    ∑ c ∈ range (NN n + 1), (if c ∈ Kset n then f c else 0) = ∑ c ∈ Kset n, f c := by
  rw [Finset.sum_ite_mem]
  congr 1
  ext c; simp [mem_K]; omega

/-! ### Columns of the new matrix -/

lemma col_partial {n : ℕ} (F : Facts n) (c m : ℕ) :
    ∑ m' ∈ range m, step n m' c = T n (y n m) c := by
  unfold step
  rw [Finset.sum_range_sub (fun m => T n (y n m) c), y_zero F, T_zero, sub_zero]

lemma card_K {n : ℕ} (hn : 1 ≤ n) : (Kset n).card = n := by
  have F := facts hn
  have h : ((Kset n).card : ℤ) = n := by
    calc ((Kset n).card : ℤ) = ∑ c ∈ Kset n, (1 : ℤ) := by simp
      _ = ∑ c ∈ Kset n, ∑ m ∈ range n, step n m c := by
          apply Finset.sum_congr rfl
          intro c _
          rw [col_partial F, y_n F, T_top F]
      _ = ∑ m ∈ range n, ∑ c ∈ Kset n, step n m c := Finset.sum_comm
      _ = ∑ m ∈ range n, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [← sumK, ← P_top F (by simpa using hm)]
          rfl
      _ = n := by simp
  exact_mod_cast h

end AsmPm

namespace AsmPm

/-! ### The `n × n` matrix -/

/-- the kept columns, in increasing order -/
noncomputable def κ {n : ℕ} (hn : 1 ≤ n) : Fin n ↪o ℕ := (Kset n).orderEmbOfFin (card_K hn)

lemma κ_mem {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : κ hn j ∈ Kset n :=
  Finset.orderEmbOfFin_mem _ _ j

lemma K_eq_map {n : ℕ} (hn : 1 ≤ n) : (Finset.univ : Finset (Fin n)).map (κ hn).toEmbedding = Kset n :=
  Finset.map_orderEmbOfFin_univ _ _

lemma mem_K_iff {n : ℕ} (hn : 1 ≤ n) (c : ℕ) : c ∈ Kset n ↔ ∃ j, κ hn j = c := by
  rw [← K_eq_map hn]; simp

lemma sum_K_eq {n : ℕ} (hn : 1 ≤ n) (G : ℕ → ℤ) : ∑ j : Fin n, G (κ hn j) = ∑ c ∈ Kset n, G c := by
  rw [← K_eq_map hn, Finset.sum_map]; rfl

/-- partial row sums of the new matrix are partial row sums `P` of the long rows -/
lemma bridge {n : ℕ} (hn : 1 ≤ n) (G : ℕ → ℤ) (k : ℕ) (hk : k ≤ n) :
    ∃ b ≤ NN n + 1, S (ext (fun j : Fin n => G (κ hn j))) k =
      ∑ c ∈ range b, (if c ∈ Kset n then G c else 0) := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · exact ⟨0, by omega, by subst h0; simp [S]⟩
  set j0 : Fin n := ⟨k - 1, by omega⟩
  have hj0K := κ_mem hn j0
  have hj0N : κ hn j0 ≤ NN n := ((mem_K).1 hj0K).1.2
  refine ⟨κ hn j0 + 1, by omega, ?_⟩
  rw [← Finset.sum_filter]
  have hset : (range (κ hn j0 + 1)).filter (· ∈ Kset n) =
      ((Finset.univ : Finset (Fin n)).filter (fun j => j.val < k)).map (κ hn).toEmbedding := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hc, hcK⟩
      obtain ⟨j, rfl⟩ := (mem_K_iff hn c).1 hcK
      refine ⟨j, ?_, rfl⟩
      have : κ hn j ≤ κ hn j0 := by omega
      rw [(κ hn).le_iff_le] at this
      have : j.val ≤ k - 1 := this
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, κ_mem hn j⟩
      have : j ≤ j0 := by change j.val ≤ k - 1; omega
      have := (κ hn).le_iff_le.2 this
      omega
  rw [hset, Finset.sum_map, Finset.sum_filter]
  unfold S
  rw [← Fin.sum_univ_eq_sum_range (fun m => ext (fun j : Fin n => G (κ hn j)) m) k]
  have hfilt : (range n).filter (· < k) = range k := by
    ext m; simp; omega
  calc ∑ i : Fin k, ext (fun j : Fin n => G (κ hn j)) i
      = ∑ m ∈ range k, ext (fun j : Fin n => G (κ hn j)) m :=
        Fin.sum_univ_eq_sum_range (fun m => ext (fun j : Fin n => G (κ hn j)) m) k
    _ = ∑ m ∈ range n, if m < k then ext (fun j : Fin n => G (κ hn j)) m else 0 := by
        rw [← Finset.sum_filter, hfilt]
    _ = ∑ j : Fin n, if j.val < k then ext (fun j : Fin n => G (κ hn j)) j.val else 0 :=
        (Fin.sum_univ_eq_sum_range (fun m => if m < k then ext (fun j : Fin n => G (κ hn j)) m else 0) n).symm
    _ = _ := by simp only [ext_val]; rfl

/-- **The construction.** Entry `(i, j)`: step `i` of the virtual rows, at the `j`-th kept column. -/
noncomputable def Amat {n : ℕ} (hn : 1 ≤ n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => step n i (κ hn j)

lemma step_sign (n m c : ℕ) : step n m c = -1 ∨ step n m c = 0 ∨ step n m c = 1 := by
  unfold step
  rcases T_mem n (y n (m + 1)) c with h | h <;> rcases T_mem n (y n m) c with h' | h' <;>
    simp [h, h']

theorem Amat_isASM {n : ℕ} (hn : 1 ≤ n) : IsASM (Amat hn) := by
  have F := facts hn
  refine ⟨fun i j => step_sign _ _ _, ?_, ?_⟩
  · -- rows
    intro i
    rw [lineAlt_iff]
    apply alt_of_ps (signN_ext _ (fun j => step_sign _ _ _))
    refine ⟨fun k hk => ?_, ?_⟩
    · obtain ⟨b, hb, e⟩ := bridge hn (step n i) k hk
      change S (ext (fun j : Fin n => step n i (κ hn j))) k = 0 ∨ _
      rw [e]
      exact P_mem F i.isLt b hb
    · rw [S_ext_full]
      change ∑ j : Fin n, step n i (κ hn j) = 1
      rw [sum_K_eq hn (step n i), ← sumK, ← P_top F i.isLt]
      rfl
  · -- columns
    intro j
    rw [lineAlt_iff]
    apply alt_of_ps (signN_ext _ (fun i => step_sign _ _ _))
    have hcol : ∀ k ≤ n, S (ext (fun i : Fin n => step n i (κ hn j))) k = T n (y n k) (κ hn j) := by
      intro k hk
      rw [← col_partial F]
      unfold S
      apply Finset.sum_congr rfl
      intro m hm
      simp at hm
      rw [ext_of_lt _ (by omega)]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [hcol k hk]; exact T_mem _ _ _
    · rw [hcol n le_rfl, y_n F, T_top F]

/-! ### The sign factorization `A = B C` with `k = ⌈log₂(n+1)⌉` -/

lemma T_bit (n x c : ℕ) : T n x c = ((x / 2 ^ (kk n - 1 - nu c) % 2 : ℕ) : ℤ) := rfl

noncomputable def Bmat {n : ℕ} (hn : 1 ≤ n) : Matrix (Fin n) (Fin (kk n)) ℤ :=
  fun i s => ((y n (i + 1) / 2 ^ (s : ℕ) % 2 : ℕ) : ℤ) - ((y n i / 2 ^ (s : ℕ) % 2 : ℕ) : ℤ)

noncomputable def Cmat {n : ℕ} (hn : 1 ≤ n) : Matrix (Fin (kk n)) (Fin n) ℤ :=
  fun s j => if (s : ℕ) = kk n - 1 - nu (κ hn j) then 1 else 0

lemma bit_mem (x t : ℕ) : ((x / 2 ^ t % 2 : ℕ) : ℤ) = 0 ∨ ((x / 2 ^ t % 2 : ℕ) : ℤ) = 1 := by
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ t) with h | h <;> simp [h]

theorem factor {n : ℕ} (hn : 1 ≤ n) : Amat hn = Bmat hn * Cmat hn := by
  have F := facts hn
  ext i j
  rw [Matrix.mul_apply]
  set s0 : Fin (kk n) := ⟨kk n - 1 - nu (κ hn j), by have := F.k1; omega⟩
  rw [Finset.sum_eq_single s0]
  · simp [Cmat, s0, Bmat, Amat, step, T_bit]
  · intro s _ hs
    have : (s : ℕ) ≠ kk n - 1 - nu (κ hn j) := fun h => hs (Fin.ext h)
    simp [Cmat, this]
  · simp

theorem Amat_pmRank {n : ℕ} (hn : 1 ≤ n) : PmRankLE (Amat hn) (Nat.clog 2 (n + 1)) := by
  refine ⟨Bmat hn, Cmat hn, ?_, ?_, factor hn⟩
  · intro i s
    simp only [Bmat]
    rcases bit_mem (y n (i + 1)) s with h | h <;> rcases bit_mem (y n i) s with h' | h' <;>
      simp [h, h']
  · intro s j
    simp only [Cmat]
    split_ifs <;> simp

/-! ## Main theorem -/

/-- **Theorem.** For every `n ≥ 1`, the least `r` such that some `n × n` alternating sign matrix
has a factorization `A = B C` into an `n × r` and an `r × n` `(0,±1)`-matrix is `⌈log₂(n+1)⌉`. -/
theorem min_pm_rank {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {r | ∃ A : Matrix (Fin n) (Fin n) ℤ, IsASM A ∧ PmRankLE A r} (Nat.clog 2 (n + 1)) :=
  ⟨⟨Amat hn, Amat_isASM hn, Amat_pmRank hn⟩, fun _ ⟨A, hA, h⟩ => pmRank_lower A hA h⟩

end AsmPm

namespace AsmPm

/-! ## Comparison with Conjecture 5.4 of Brualdi–Dahl: `r*±(𝒜ₙ) = ⌈2√(n+1) − 2⌉` -/

lemma pow_big (m : ℕ) (hm : 5 ≤ m) : (m + 2) ^ 2 < 2 ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have e : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
    rw [e]; nlinarith

lemma nat_part {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 (n + 1) + 1) ^ 2 < 4 * (n + 1) ∧
      (4 * (n + 1) ≤ (Nat.clog 2 (n + 1) + 2) ^ 2 ↔
        n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8) := by
  have hhi : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
  have hm1 : 0 < Nat.clog 2 (n + 1) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by simp; omega)
  have hlo : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (by omega)
  generalize Nat.clog 2 (n + 1) = m at hhi hm1 hlo ⊢
  by_cases hm5 : 5 ≤ m
  · have hb := pow_big m hm5
    have h4 : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
      rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
    have h16 : 2 ^ 4 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsq : (m + 1) ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    refine ⟨by omega, ⟨fun h => by omega, fun h => by omega⟩⟩
  · have hm4 : m ≤ 4 := by omega
    interval_cases m <;> simp at hlo hhi ⊢ <;> omega

/-- **Comparison with the conjecture.** For `n ≥ 1`, `⌈log₂(n+1)⌉ ≤ ⌈2√(n+1) − 2⌉`, with
equality exactly for `n ∈ {1, 2, 3, 4, 5, 8}`. -/
theorem conjecture_compare {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.clog 2 (n + 1) : ℤ) ≤ ⌈2 * Real.sqrt (n + 1) - 2⌉) ∧
      ((Nat.clog 2 (n + 1) : ℤ) = ⌈2 * Real.sqrt (n + 1) - 2⌉ ↔
        n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8) := by
  obtain ⟨h1, h2⟩ := nat_part hn
  generalize Nat.clog 2 (n + 1) = m at h1 h2 ⊢
  have hA : ((m : ℤ) - 1 : ℤ) < ⌈2 * Real.sqrt (n + 1) - 2⌉ := by
    rw [Int.lt_ceil]
    have h1' : (((m + 1) ^ 2 : ℕ) : ℝ) < ((4 * (n + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1'
    have : ((m : ℝ) + 1) / 2 < Real.sqrt (n + 1) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith
    push_cast
    linarith
  have hB : ⌈2 * Real.sqrt (n + 1) - 2⌉ ≤ (m : ℤ) ↔ 4 * (n + 1) ≤ (m + 2) ^ 2 := by
    rw [Int.ceil_le]
    have e : (2 * Real.sqrt (n + 1) - 2 ≤ ((m : ℤ) : ℝ)) ↔
        Real.sqrt (n + 1) ≤ ((m : ℝ) + 2) / 2 := by
      push_cast; constructor <;> intro h <;> linarith
    rw [e, Real.sqrt_le_left (by positivity)]
    constructor
    · intro h
      have : ((4 * (n + 1) : ℕ) : ℝ) ≤ (((m + 2) ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    · intro h
      have : ((4 * (n + 1) : ℕ) : ℝ) ≤ (((m + 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this
      nlinarith
  refine ⟨by omega, ?_⟩
  rw [← h2, ← hB]
  omega

end AsmPm

namespace AsmPm

/-- **Main theorem**, both parts together. -/
theorem main {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {r | ∃ A : Matrix (Fin n) (Fin n) ℤ, IsASM A ∧ PmRankLE A r} (Nat.clog 2 (n + 1)) ∧
      ((Nat.clog 2 (n + 1) : ℤ) = ⌈2 * Real.sqrt (n + 1) - 2⌉ ↔
        n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8) :=
  ⟨min_pm_rank hn, (conjecture_compare hn).2⟩

end AsmPm

namespace AsmPm

/-! ## Sanity checks: the definitions are not vacuous -/

-- an ASM with a `-1`, and a permutation matrix
example : IsASM (![![0, 1, 0], ![1, -1, 1], ![0, 1, 0]] : Matrix (Fin 3) (Fin 3) ℤ) := by
  refine ⟨by unfold IsSign; decide, ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
    exact ⟨by decide, by decide, by decide, by decide⟩
example : IsASM (![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℤ) := by
  refine ⟨by unfold IsSign; decide, ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
    exact ⟨by decide, by decide, by decide, by decide⟩
-- not ASMs, each failing the clause named
-- two consecutive nonzero entries of the same sign (row 0 of the all-ones matrix)
example : ¬ IsASM (![![1, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℤ) := fun h =>
  absurd ((h.2.1 0).2.2.2 0 1 (by decide) (by decide) (by decide) (by decide)) (by decide)
-- a line ending in `-1` (row 1)
example : ¬ IsASM (![![1, 0], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℤ) := fun h =>
  absurd ((h.2.1 1).2.1 1 (by decide) (by decide)) (by decide)
-- a zero line (row 2)
example : ¬ IsASM (![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] : Matrix (Fin 3) (Fin 3) ℤ) := fun h =>
  absurd (h.2.1 2).1 (by decide)
-- an entry outside `{-1, 0, 1}`
example : ¬ IsASM (![![2, -1], ![-1, 2]] : Matrix (Fin 2) (Fin 2) ℤ) := fun h =>
  absurd (h.1 0 0) (by decide)
-- a line beginning with `-1` (column 0)
example : ¬ IsASM (![![-1, 1, 1], ![1, 0, 0], ![1, 0, 0]] : Matrix (Fin 3) (Fin 3) ℤ) := fun h =>
  absurd ((h.2.2 0).2.1 0 (by decide) (by decide)) (by decide)

/-! ## The smallest counterexample, `n = 6` -/

lemma clog_7 : Nat.clog 2 (6 + 1) = 3 := by
  have h1 : Nat.clog 2 (6 + 1) ≤ 3 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num)
  have h2 : 2 < Nat.clog 2 (6 + 1) := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num)
  omega

/-- For `n = 6` the least ±-rank of an ASM is `3` … -/
theorem n6_min : IsLeast {r | ∃ A : Matrix (Fin 6) (Fin 6) ℤ, IsASM A ∧ PmRankLE A r} 3 := by
  have := min_pm_rank (n := 6) (by norm_num)
  rwa [clog_7] at this

/-- … while Conjecture 5.4 predicts `⌈2√7 − 2⌉ = 4`. -/
theorem n6_conj : ⌈2 * Real.sqrt (6 + 1) - 2⌉ = 4 := by
  rw [Int.ceil_eq_iff]
  have h7 : (0 : ℝ) ≤ 6 + 1 := by norm_num
  have hs := Real.sq_sqrt h7
  have hp := Real.sqrt_nonneg (6 + 1 : ℝ)
  constructor
  · push_cast; nlinarith
  · push_cast; nlinarith

end AsmPm

#print axioms AsmPm.n6_min
#print axioms AsmPm.n6_conj

#print axioms AsmPm.main
#print axioms AsmPm.min_pm_rank
#print axioms AsmPm.conjecture_compare
