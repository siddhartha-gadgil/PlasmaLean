/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnPanel
public import PlasmaLean.Design.CircularMovingGraphBurnCalibrateLaunch
import TauCeti.MeasureTheory.Integral.Bochner.Affine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Panel estimates on the calibrated launch product -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

variable {d t T : ℝ}

/-- Convert standard launch coordinates into physical velocities. -/
def physicalPair (d t T : ℝ) : (Space × Space) →ₗ[ℝ] (Space × Space) :=
  ((√(d/T))⁻¹ • LinearMap.fst ℝ Space Space).prod
    ((√(t/T))⁻¹ • LinearMap.snd ℝ Space Space)

/-- Include both incident acceptance factors. -/
def accepted (c k : ℝ → ℝ) (d t T : ℝ) (p : Space × Space) :=
  c (energyAt T p.1) * c (energyAt T p.2) * k (relative d t (physicalPair d t T p))

private theorem standard_pair (f : Space × Space → ℝ) :
    (∫ p, f p ∂standard.prod standard) = ∫ p, incoming 1 1 1 p*f p := by
  have m : Measurable (fun v => ENNReal.ofReal (gasMax 1 v)) := by unfold gasMax; fun_prop
  rw [standard, prod_withDensity m m,
    integral_withDensity_eq_integral_toReal_smul
      (by unfold gasMax; fun_prop)
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (gasMax_pos zero_lt_one _).le, smul_eq_mul, incoming, div_one]
  rfl

private theorem kinetic_scale (hd : 0 < d) (hT : 0 < T) (v : Space) :
    d * ‖(√(d/T))⁻¹ • v‖^2 = energyAt T v := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
  unfold energyAt
  field_simp

private theorem max_scale (hd : 0 < d) (hT : 0 < T) (v : Space) :
    gasMax 1 v = (gasZ (d/T)/gasZ 1) * gasMax (d/T) ((√(d/T))⁻¹ • v) := by
  have e : -(d/T) * ‖(√(d/T))⁻¹ • v‖^2 = -‖v‖^2 := by
    have q := kinetic_scale hd hT v
    unfold energyAt at q
    field_simp
    simpa only [one_div] using congrArg Neg.neg q
  unfold gasMax
  rw [e, neg_one_mul]
  have z := gasZ_pos (div_pos hd hT)
  field_simp

private theorem scaled (hd : 0 < d) (ht : 0 < t) (hT : 0 < T)
    (f : Space × Space → ℝ) :
    (∫ p, f (physicalPair d t T p) ∂standard.prod standard) =
      ((gasZ (d/T)/gasZ 1 * (gasZ (t/T)/gasZ 1))*|LinearMap.det (physicalPair d t T)|⁻¹) *
      (∫ p, incoming d t T p*f p) := by
  let : (volume : Measure (Space × Space)).IsAddHaarMeasure := by
    change ((volume : Measure Space).prod volume).IsAddHaarMeasure
    infer_instance
  have w (p) : incoming 1 1 1 p =
      (gasZ (d/T)/gasZ 1 * (gasZ (t/T)/gasZ 1)) * incoming d t T (physicalPair d t T p) := by
    simp only [incoming, div_one, max_scale hd hT p.1, max_scale ht hT p.2]
    rw [mul_mul_mul_comm]
    rfl
  rw [standard_pair]
  simp_rw [w,mul_assoc]
  rw [integral_const_mul,integral_const_mul,Measure.integral_comp_linearMap (volume : Measure (Space × Space))
    (fun p => incoming d t T p*f p) (physicalPair d t T),smul_eq_mul]

/-- Change variables from the two standard probability measures to the
physical product Maxwellian used by the panel integrals. -/
theorem physical_integral (hd : 0 < d) (ht : 0 < t) (hT : 0 < T)
    (f : Space × Space → ℝ) :
    (∫ p, f (physicalPair d t T p) ∂standard.prod standard) =
      ∫ p, incoming d t T p*f p := by
  have h := scaled hd ht hT (fun _ => 1)
  simp only [integral_const, probReal_univ, one_smul, mul_one, incoming_mass hd ht hT] at h
  rw [scaled hd ht hT, ← h, one_mul]

/-- Transfer all four raw moment bounds to the actual truncated product law.
Capping the input energy only decreases the numerator of the last moment. -/
theorem calibrated_moments {c k : ℝ → ℝ} (h : FilterLaw c) (hd : 0 < d)
    (ht : 0 < t) (hT : T ∈ Icc 15 15.01)
    (ck : Continuous k) (bk : ∀ E, k E ∈ Icc 0 16.9)
    (mean : (∫ p, incoming d t T p*k (relative d t p)) ∈ Icc 2.541 2.701)
    (sq : (∫ p, incoming d t T p*k (relative d t p)^2) ≤ 26.96)
    (loss : (∫ p, incoming d t T p*(k (relative d t p)*(d*‖p.1‖^2+t*‖p.2‖^2))) ≤ 190.5) :
    let μ := (h.cut hT).law
    let g := accepted c k d t T
    (∀ z, g z ∈ Icc 0 16.9) ∧
    (∫ z, g z ∂μ.prod μ) ∈ Ico 2.54 2.71 ∧
    (∫ z, g z ^ 2 ∂μ.prod μ) ≤ 27 ∧
    (∫ z, (capped T z.1 + capped T z.2) * g z ∂μ.prod μ) ≤ 191 := by
  have pt : 0 < T := by linarith [hT.1]
  let f := fun p => k (relative d t (physicalPair d t T p))
  have cf : Continuous f := by unfold f relative; fun_prop
  have bf (p) : f p ∈ Icc 0 16.9 := bk _
  have cp (v) : 0 ≤ capped T v := by unfold capped energyAt; positivity
  have ie : Integrable (energyAt T) standard := by
    by_contra hi
    have e := energy_mean T
    rw [integral_undef hi] at e
    linarith
  have ib := (ie.comp_fst standard).add (ie.comp_snd standard)
  have ii : Integrable (fun p => f p * (energyAt T p.1 + energyAt T p.2))
      (standard.prod standard) :=
    ib.bdd_mul cf.measurable.aestronglyMeasurable (c := 16.9) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (bf p).1]; exact (bf p).2)
  have ll := (physical_integral hd ht pt
    (fun p => k (relative d t p)*(d*‖p.1‖^2+t*‖p.2‖^2))).trans_le loss
  change (∫ p, f p * (d*‖(√(d/T))⁻¹ • p.1‖^2 + t*‖(√(t/T))⁻¹ • p.2‖^2)
    ∂standard.prod standard) ≤ _ at ll
  simp_rw [kinetic_scale hd pt, kinetic_scale ht pt] at ll
  have ic : Integrable (fun p => (capped T p.1 + capped T p.2)*f p)
      (standard.prod standard) := by
    apply ii.mono' (by unfold capped energyAt; fun_prop)
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (cp _) (cp _)) (bf _).1)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (add_le_add (min_le_left _ _) (min_le_left _ _)) (bf _).1
  have nc := h.cont
  have mg : Measurable (accepted c k d t T) := by
    change Measurable (fun p => c (energyAt T p.1) * c (energyAt T p.2) * f p)
    unfold energyAt
    fun_prop
  refine (h.cut hT).moments (h.cut hT) cf.measurable mg (fun p => (bf p).2) ?_ ?_ ?_ cp cp
    ic ?_ ?_ ?_ ?_
  · exact fun _ => mul_nonneg (mul_nonneg (h.range _).1 (h.range _).1) (bk _).1
  · intro p
    exact mul_le_of_le_one_left (bf p).1
      ((mul_le_of_le_one_right (h.range _).1 (h.range _).2).trans (h.range _).2)
  · intro p a b
    rw [accepted, h.full _ ((min_le_iff.mp a).resolve_right (by norm_num)),
      h.full _ ((min_le_iff.mp b).resolve_right (by norm_num)), one_mul, one_mul]
  · exact mean.1.trans_eq (physical_integral hd ht pt (fun p => k (relative d t p))).symm
  · exact (physical_integral hd ht pt (fun p => k (relative d t p))).trans_le mean.2
  · exact (physical_integral hd ht pt (fun p => k (relative d t p)^2)).trans_le sq
  · refine (integral_mono ic ii ?_).trans ll
    intro p
    change (capped T p.1 + capped T p.2) * f p ≤ f p * (energyAt T p.1 + energyAt T p.2)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (add_le_add (min_le_left _ _) (min_le_left _ _)) (bf _).1

/- The panel sums suffice for all the moment inputs to depletion and the energy ledger. -/
variable {a kl ku wl wu : ℕ → ℝ} {m n : ℕ} in
theorem panel_launch {c k : ℝ → ℝ} (h : FilterLaw c) (hd : 0 < d)
    (ht : 0 < t) (hT : T ∈ Icc 15 15.01)
    (ck : Continuous k) (bk : ∀ E, k E ∈ Icc 0 16.9)
    (off : ∀ x ∉ Ioo (8:ℝ) 90, k x = 0)
    (mn : m ≤ n) (left : a m = 8) (right : a n = 90) (mono : Monotone a)
    (bounds : ∀ i ∈ Finset.Ico m n, 0 ≤ kl i ∧ 0 ≤ wl i ∧
      ∀ E ∈ Icc (a i) (a (i+1)), k E ∈ Icc (kl i) (ku i) ∧
        gammaWeight (E/T)/T ∈ Icc (wl i) (wu i))
    (lo : 2.541 ≤ ∑ i ∈ Finset.Ico m n, (a (i+1)-a i) * (wl i * kl i))
    (hi : (∑ i ∈ Finset.Ico m n, (a (i+1)-a i) * (wu i * ku i)) ≤ 2.701)
    (sq : (∑ i ∈ Finset.Ico m n, (a (i+1)-a i) * (wu i * ku i ^ 2)) ≤ 26.96)
    (loss : (∑ i ∈ Finset.Ico m n,
      (a (i+1)-a i) * (wu i * (ku i * (a (i+1) + 3*15.01/2)))) ≤ 190.5) :
    let μ := (h.cut hT).law
    let g := accepted c k d t T
    (∀ z, g z ∈ Icc 0 16.9) ∧
    (∫ z, g z ∂μ.prod μ) ∈ Ico 2.54 2.71 ∧
    (∫ z, g z ^ 2 ∂μ.prod μ) ≤ 27 ∧
    (∫ z, (capped T z.1 + capped T z.2) * g z ∂μ.prod μ) ≤ 191 := by
  obtain ⟨u,v,w⟩ := panel_moments hd ht (by linarith [hT.1] : 0 < T) hT.2 ck off
    mn left right mono bounds
  exact calibrated_moments h hd ht hT ck bk ⟨lo.trans u.1,u.2.trans hi⟩
    (v.trans sq) (w.trans loss)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
