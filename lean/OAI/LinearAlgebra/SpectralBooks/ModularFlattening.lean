import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The modular flattening obstruction

The matrix argument of *Arithmetic tensor geometry*, Lemma 5.2, pp. 12–13.
We expand by rows instead of estimating singular values.
-/

namespace OAI.LinearAlgebra.SpectralBooks

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem mixed_rows (B E : Matrix ι ι ℝ) (s : Finset ι)
    (h : (Matrix.of (s.piecewise B E)).det ≠ 0) : s.card ≤ B.rank := by
  have hi := (linearIndependent_rows_of_det_ne_zero h).comp
    (fun i : s => i.val) Subtype.val_injective
  change LinearIndependent ℝ (fun i : s => Matrix.of (s.piecewise B E) i.val) at hi
  rw [rank_eq_finrank_span_row]
  have hr : Set.range (fun i : s => Matrix.of (s.piecewise B E) i.val) ⊆ Set.range B.row := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, by funext j; simp [row, Finset.piecewise]⟩
  have hl := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) hr)
  rw [finrank_span_eq_card hi, Fintype.card_coe] at hl
  exact hl

private theorem mixed_bound (B E : Matrix ι ι ℝ) (s : Finset ι) {H : ℝ}
    (hH : 1 ≤ H) (hb : ∀ i j, |B i j| ≤ H) (he : ∀ i j, |E i j| ≤ 1) :
    |(Matrix.of (s.piecewise B E)).det| ≤
      (Fintype.card ι : ℝ) ^ Fintype.card ι * H ^ B.rank := by
  have hp : 0 ≤ H := by linarith
  by_cases h : (Matrix.of (s.piecewise B E)).det = 0
  · rw [h, abs_zero]
    positivity
  rw [det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (H ^ B.rank) ?_).trans ?_
  · intro σ _
    rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, abs_prod]
    let f : ι → ℝ := fun i => if i ∈ s then H else 1
    calc
      _ ≤ ∏ i, f (σ i) := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro i _
        by_cases hi : σ i ∈ s
        · simpa [f, hi, Finset.piecewise] using hb (σ i) i
        · simpa [f, hi, Finset.piecewise] using he (σ i) i
      _ = H ^ s.card := by rw [Equiv.prod_comp σ f]; simp [f]
      _ ≤ _ := pow_le_pow_right₀ hH (mixed_rows B E s h)
  · rw [nsmul_eq_mul, card_univ, Fintype.card_perm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow _) (by positivity)

/-- A low-rank matrix with bounded entries plus an entrywise unit error.
Only rows taken from the first matrix incur a factor of H. -/
theorem abs_det_add_le_rank (B E : Matrix ι ι ℝ) {H : ℝ}
    (hH : 1 ≤ H) (hb : ∀ i j, |B i j| ≤ H) (he : ∀ i j, |E i j| ≤ 1) :
    |(B + E).det| ≤ 2 ^ Fintype.card ι *
      ((Fintype.card ι : ℝ) ^ Fintype.card ι * H ^ B.rank) := by
  change |detRowAlternating (B.row + E.row)| ≤ _
  rw [AlternatingMap.map_add_univ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (s : Finset ι) : detRowAlternating (s.piecewise B.row E.row) =
      (Matrix.of (s.piecewise B E)).det := by
    apply congrArg detRowAlternating
    funext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, row]
  simp_rw [hs]
  simpa only [card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    using sum_le_card_nsmul univ _ _ (fun s _ => mixed_bound B E s hH hb he)

private theorem odd_det (d : ℤ) (hd : Odd d) (N : Matrix ι ι ℤ) :
    (d • (1 : Matrix ι ι ℤ) + (2 : ℤ) • N).det ≠ 0 := by
  intro h
  have hm := congrArg (fun x : ℤ => (x : ZMod 2)) h
  rw [Int.cast_det] at hm
  have ht : (2 : ZMod 2) = 0 := by decide
  have he : (d • (1 : Matrix ι ι ℤ) + (2 : ℤ) • N).map (fun x => (x : ZMod 2)) = 1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, hd.intCast_zmod_two, ht]
    simp [Matrix.one_apply]
  rw [he, det_one] at hm
  simp at hm

/-- The submatrix on words of length n in the chosen minor. -/
def minorPower (A : Matrix ι ι ℤ) (n : ℕ) : Matrix (Fin n → ι) (Fin n → ι) ℤ :=
  Matrix.of fun x y => ∏ k, A (x k) (y k)

private theorem minorPower_adjugate (A : Matrix ι ι ℤ) (n : ℕ) :
    minorPower A.adjugate n * minorPower A n = A.det ^ n • (1 : Matrix _ _ ℤ) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hh := Fintype.prod_sum (κ := fun _ : Fin n => ι)
    (fun k j => A.adjugate (x k) j * A j (y k))
  simp only [minorPower, Matrix.of_apply, ← Finset.prod_mul_distrib, ← hh]
  have hu (k : Fin n) : (∑ j, A.adjugate (x k) j * A j (y k)) =
      if x k = y k then A.det else 0 := by
    rw [← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp_rw [hu]
  simp [Fintype.prod_ite_zero, ← funext_iff, mul_ite]

/-- A perturbation divisible by a sufficiently high power of two preserves
nonsingularity. The threshold depends on the original minor, not its dimension
after taking powers. -/
theorem minorPower_det_ne_zero (A : Matrix ι ι ℤ) {v c n : ℕ} {d : ℤ}
    (hd : Odd d) (ha : A.det = 2 ^ v * d) (hc : v < c) (hn : 0 < n)
    (N : Matrix (Fin n → ι) (Fin n → ι) ℤ) :
    (minorPower A n + (2 : ℤ) ^ (c * n) • N).det ≠ 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right hc hn))
  let D := minorPower A.adjugate n
  have he : D * (minorPower A n + (2 : ℤ) ^ (c * n) • N) =
      (2 : ℤ) ^ (v * n) • (d ^ n • (1 : Matrix _ _ ℤ) +
        (2 : ℤ) • ((2 : ℤ) ^ k • (D * N))) := by
    rw [mul_add, Matrix.mul_smul, minorPower_adjugate, ha, mul_pow, ← pow_mul,
      hk, pow_add, pow_succ, smul_add, smul_smul, smul_smul, smul_smul, mul_assoc]
  intro hz
  have hh := congrArg Matrix.det he
  rw [det_mul, hz, mul_zero, det_smul] at hh
  exact (mul_ne_zero (by positivity) (odd_det _ hd.pow _)) hh.symm

private theorem scaled_det_bound (M : Matrix ι ι ℤ) (hm : M.det ≠ 0)
    (B : Matrix ι ι ℝ) {p q : ℕ}
    (hb : ∀ i j, |B i j| ≤ 2 ^ q)
    (he : ∀ i j, |(M i j : ℝ) - B i j| ≤ ((2 : ℝ) ^ p)⁻¹) :
    (2 : ℝ) ^ (p * Fintype.card ι) ≤ 2 ^ Fintype.card ι *
      ((Fintype.card ι : ℝ) ^ Fintype.card ι * (2 ^ (p + q)) ^ B.rank) := by
  let X := M.map (fun x => (x : ℝ))
  let t := (2 : ℝ) ^ p
  have ht : 0 < t := by unfold t; positivity
  have h₁ (i j : ι) : |(t • B) i j| ≤ 2 ^ (p + q) := by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht, pow_add]
    exact mul_le_mul_of_nonneg_left (hb i j) ht.le
  have h₂ (i j : ι) : |(t • (X - B)) i j| ≤ 1 := by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (he i j) ht.le).trans (mul_inv_cancel₀ ht.ne').le
  have h := abs_det_add_le_rank _ _ (one_le_pow₀ (by norm_num)) h₁ h₂
  rw [← smul_add, add_sub_cancel, det_smul, abs_mul, abs_of_pos (pow_pos ht _),
    rank_smul_of_mem_nonZeroDivisors B (mem_nonZeroDivisors_of_ne_zero ht.ne')] at h
  have ha : 1 ≤ |X.det| := by
    unfold X
    rw [← Int.cast_det, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  rw [pow_mul]
  exact (le_mul_of_one_le_right (by positivity) ha).trans h

/-- A finite rank obstruction for the two errors in Lemma 5.2.
For fixed accuracy rate c and height rate C the approximant must have
rank at least a constant fraction of the dimension of the powered minor. -/
theorem modular_flattening_rank_bound (A : Matrix ι ι ℤ) {a v c C n : ℕ} {d : ℤ}
    (hd : Odd d) (ha : A.det = 2 ^ v * d) (hc : v < c) (hn : 0 < n)
    (hr : Fintype.card ι ≤ 2 ^ a) (hsize : a + 2 ≤ c)
    (N : Matrix (Fin n → ι) (Fin n → ι) ℤ) (B : Matrix (Fin n → ι) (Fin n → ι) ℝ)
    (hb : ∀ i j, |B i j| ≤ 2 ^ (C * n))
    (he : ∀ i j, |((minorPower A n i j + 2 ^ (c * n) * N i j : ℤ) : ℝ) - B i j| ≤
      ((2 : ℝ) ^ (c * n))⁻¹) :
    Fintype.card ι ^ n ≤ (c + C) * B.rank := by
  have h := scaled_det_bound _ (minorPower_det_ne_zero A hd ha hc hn N) B hb
    (p := c * n) he
  rw [Fintype.card_fun, Fintype.card_fin] at h
  let m := Fintype.card ι ^ n
  have hm : (m : ℝ) ≤ 2 ^ (a * n) := by
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hr n
  have hh : (2 : ℝ) ^ (c * n * m) ≤ 2 ^ m *
      ((2 ^ (a * n)) ^ m * (2 ^ (c * n + C * n)) ^ B.rank) :=
    h.trans (by gcongr)
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, pow_le_pow_iff_right₀ (by norm_num)] at hh
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n * m ≤ c * n * m - (m + a * n * m) := by
      have h₁ := Nat.mul_le_mul_right m (Nat.mul_le_mul_right n hsize)
      have h₂ := Nat.mul_le_mul_right m hn
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2] at h₁
      omega
    _ ≤ (c * n + C * n) * B.rank := by omega
    _ = n * ((c + C) * B.rank) := by ring

private theorem det_odd_part (z : ℤ) (hz : z ≠ 0) :
    ∃ (v : ℕ) (d : ℤ), Odd d ∧ z = 2 ^ v * d := by
  obtain ⟨v, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hz)
  have ho : Odd (m : ℤ) := by exact_mod_cast hm
  rcases Int.natAbs_eq_iff.mp he with h | h
  · exact ⟨v, m, ho, by simpa using h⟩
  · exact ⟨v, -m, ho.neg, by simpa using h⟩

open Filter

/-- The powered-minor obstruction in Lemma 5.2. Choose the accuracy rate
before the height bound. For any smaller exponential base b (in the paper,
2^ε times the supply flattening rank), every sufficiently large power
requires rank strictly greater than b^n, uniformly in the integral error N. -/
theorem modular_flattening_obstruction (A : Matrix ι ι ℤ) (ha : A.det ≠ 0) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ c ≥ c₀, ∀ (C : ℕ) (b : ℝ), 0 ≤ b → b < Fintype.card ι →
    ∀ᶠ n : ℕ in atTop, ∀ (N : Matrix (Fin n → ι) (Fin n → ι) ℤ)
      (B : Matrix (Fin n → ι) (Fin n → ι) ℝ),
      (∀ i j, |B i j| ≤ 2 ^ (C * n)) →
      (∀ i j, |((minorPower A n i j + 2 ^ (c * n) * N i j : ℤ) : ℝ) - B i j| ≤
        ((2 : ℝ) ^ (c * n))⁻¹) →
      b ^ n < (B.rank : ℝ) := by
  obtain ⟨v, d, hd, hv⟩ := det_odd_part _ ha
  obtain ⟨a, hr⟩ := pow_unbounded_of_one_lt (Fintype.card ι) (by decide : 1 < (2 : ℕ))
  refine ⟨max (v + 1) (a + 2), by omega, ?_⟩
  intro c hc C b hb hbr
  let r : ℝ := Fintype.card ι
  have hrp : 0 < r := hb.trans_lt hbr
  let K : ℝ := ↑(c + C : ℕ)
  have hk : 0 < K := by unfold K; exact_mod_cast (show 0 < c + C by omega)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hrp.le)
    ((div_lt_one hrp).mpr hbr)
  filter_upwards [ht.eventually (gt_mem_nhds (inv_pos.mpr hk)), eventually_gt_atTop 0]
    with n h hn
  intro N B hB he
  have hl := modular_flattening_rank_bound A hd hv (by omega) hn hr.le (by omega) N B hB he
  have hu : r ^ n ≤ K * B.rank := by unfold r K; exact_mod_cast hl
  change (b / r) ^ n < K⁻¹ at h
  rw [div_pow, div_lt_iff₀ (pow_pos hrp _), inv_mul_eq_div, lt_div_iff₀ hk] at h
  exact lt_of_mul_lt_mul_left (by rw [mul_comm] at h; exact h.trans_le hu) hk.le

end OAI.LinearAlgebra.SpectralBooks
