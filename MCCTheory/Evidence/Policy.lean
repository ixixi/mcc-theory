module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
A simultaneous one-sided confidence bound. The code is fixed before observing
the sample. Independence is required within each policy, never across policies.
-/

@[expose] public section
namespace MCCTheory.Evidence
open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {δ : ℝ}

/-- Confidence penalty for a policy described by a binary word of length l. -/
noncomputable def penalty (n l : ℕ) (δ : ℝ) :=
  √(((l : ℝ) * log 2 + log (1 / δ)) / (2 * n))

noncomputable def avg (X : Fin n → Ω → ℝ) (ω : Ω) := (∑ i, X i ω) / n

private theorem tail_identity (hn : 0 < n) (l : ℕ) (hd : 0 < δ) (hu : δ ≤ 1) :
    exp (-((n : ℝ) * penalty n l δ) ^ 2 / (2 * (n * (1 / 2 : ℝ)^2))) =
      δ * (1 / 2 : ℝ) ^ l := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hg := log_nonneg ((le_div_iff₀ hd).mpr (by simpa using hu))
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold penalty
  rw [mul_pow, sq_sqrt (by positivity)]
  have h : -((n : ℝ) ^ 2 * ((l * log 2 + log (1 / δ)) / (2 * n))) /
      (2 * (n * (1 / 2 : ℝ)^2)) = log δ + l * log (1 / 2) := by
    rw [one_div, log_inv, one_div (2 : ℝ), log_inv]
    field_simp
    ring
  rw [h, exp_add, exp_log hd, exp_natCast_mul, exp_log (by norm_num : (0:ℝ) < 1 / 2)]

/-- Failure probability for one fixed coded policy. Only common expectation,
boundedness and independence of its n observations are needed. -/
theorem policy_tail (hn : 0 < n) (l : ℕ) (hd : 0 < δ) (hu : δ ≤ 1)
    (X : Fin n → Ω → ℝ) (m : ℝ) (hi : iIndepFun X μ)
    (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ i, (∫ ω, X i ω ∂μ) = m) :
    μ.real {ω | m < avg X ω - penalty n l δ} ≤ δ * (1 / 2 : ℝ) ^ l := by
  let Y := fun (i : Fin n) (ω : Ω) => X i ω - m
  have hy : iIndepFun Y μ :=
    hi.comp (fun _ x => x - m) (fun _ => measurable_id.sub_const m)
  have hg (i : Fin n) : HasSubgaussianMGF (Y i) ((1 / 2 : ℝ≥0)^2) μ := by
    simpa [he i, Y] using hasSubgaussianMGF_of_mem_Icc (hm i) (hb i)
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hy
    (c := fun _ => (1 / 2 : ℝ≥0)^2) (s := Finset.univ) (fun i _ => hg i)
    (show 0 ≤ (n : ℝ) * penalty n l δ by unfold penalty; positivity)
  refine le_trans (measureReal_mono ?_) (h.trans ?_)
  · intro ω hω
    change m < (∑ i, X i ω) / n - penalty n l δ at hω
    have ht := (lt_div_iff₀ hp).mp (lt_sub_iff_add_lt.mp hω)
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · simpa using (tail_identity hn l hd hu).le

/-- The probability that any policy violates its bound is at most δ, even
when the evaluator may choose a codeword after seeing the observations. -/
theorem simultaneous_policies (hn : 0 < n) (hd : 0 < δ) (hu : δ ≤ 1)
    {S : Set (List Bool)} (hs : IsPrefixFree S) (X : S → Fin n → Ω → ℝ) (m : S → ℝ)
    (hi : ∀ w, iIndepFun (X w) μ) (hm : ∀ w i, AEMeasurable (X w i) μ)
    (hb : ∀ w i, ∀ᵐ ω ∂μ, X w i ω ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ w i, (∫ ω, X w i ω ∂μ) = m w) :
    μ {ω | ∃ w : S, m w < avg (X w) ω - penalty n w.val.length δ} ≤ ENNReal.ofReal δ := by
  let bad := fun w : S => {ω | m w < avg (X w) ω - penalty n w.val.length δ}
  let mass := fun w : S => (1 / 2 : ℝ)^w.val.length
  have hsum : Summable mass := by simpa [mass] using hs.summable_one_div_card_pow_length
  have hkraft : ∑' w, mass w ≤ 1 := by
    simpa [mass] using hs.tsum_one_div_card_pow_length_le_one
  have hp (w : S) : μ (bad w) ≤ ENNReal.ofReal (δ * mass w) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (policy_tail hn _ hd hu (X w) (m w) (hi w) (hm w) (hb w) (he w))
  calc
    μ {ω | ∃ w : S, m w < avg (X w) ω - penalty n w.val.length δ} ≤ μ (⋃ w, bad w) := by
      apply measure_mono
      rintro ω ⟨w, hw⟩
      exact Set.mem_iUnion.mpr ⟨w, hw⟩
    _ ≤ ∑' w, μ (bad w) := measure_iUnion_le _
    _ ≤ ∑' w, ENNReal.ofReal (δ * mass w) := tsum_le_tsum hp
    _ = ENNReal.ofReal (∑' w, δ * mass w) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold mass; positivity) (hsum.mul_left δ)).symm
    _ ≤ ENNReal.ofReal δ := by
      rw [tsum_mul_left]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hd.le hkraft)

end MCCTheory.Evidence
