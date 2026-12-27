/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupMonotone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Real Metric
open scoped ContDiff

def radius (a : Space) (ε : ℝ) (x : Space) := √(‖x-a‖^2 + ε^2)

theorem radius_lo (a : Space) (ε : ℝ) (x : Space) : dist x a ≤ radius a ε x := by
  rw [dist_eq_norm,radius,Real.le_sqrt (by positivity) (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem radius_hi (a : Space) {ε : ℝ} (p : 0 < ε) (x : Space) :
    radius a ε x ≤ dist x a + ε := by
  rw [dist_eq_norm,radius,Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [norm_nonneg (x-a)]⟩

theorem radius_lip (a : Space) (ε : ℝ) : LipschitzWith 1 (radius a ε) := by
  have h (x y : Space) : radius a ε x ≤ radius a ε y + dist x y := by
    rw [radius,Real.sqrt_le_iff]
    have b := mul_le_mul_of_nonneg_right (radius_lo a ε y) (dist_nonneg (x:=x) (y:=y))
    rw [dist_eq_norm y a] at b
    have j : radius a ε y ^ 2 = ‖y-a‖^2 + ε^2 := Real.sq_sqrt (by positivity)
    have z := dist_triangle x y a
    rw [dist_eq_norm x a,dist_eq_norm y a] at z
    exact ⟨add_nonneg (dist_nonneg.trans (radius_lo _ _ _)) dist_nonneg,
      by nlinarith [pow_le_pow_left₀ (norm_nonneg _) z 2]⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  constructor <;> linarith [h x y,h y x,dist_comm x y]

theorem transition_flat {x : ℝ} (h : x < 0 ∨ 1 < x) : deriv smoothTransition x = 0 := by
  rcases h with h|h
  · have e : smoothTransition =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      (gt_mem_nhds h : ∀ᶠ y in 𝓝 x, y < 0).mono fun _ q =>
        smoothTransition.zero_of_nonpos q.le
    rw [e.deriv_eq,deriv_const]
  have e : smoothTransition =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
    (lt_mem_nhds h : ∀ᶠ y in 𝓝 x, 1 < y).mono fun _ q =>
      smoothTransition.one_of_one_le q.le
  rw [e.deriv_eq,deriv_const]

def front (a : Space) (R ε t : ℝ) (x : Space) := (R-t-radius a ε x)/ε
def mask (a : Space) (R ε t : ℝ) (x : Space) := smoothTransition (front a R ε t x)
def rate (a : Space) (R ε t : ℝ) (x : Space) :=
  -(deriv smoothTransition (front a R ε t x) / ε)

theorem mask_weight (a : Space) (R : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ K, Weight (mask a R ε) (rate a R ε) K := by
  have c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have cr : ContDiff ℝ ∞ (radius a ε) :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).sqrt (by
      intro x
      simp only [id_eq]
      positivity)
  have f (t) : ContDiff ℝ ∞ (front a R ε t) := (contDiff_const.sub cr).div_const ε
  have k : HasCompactSupport (deriv smoothTransition) :=
    HasCompactSupport.intro (isCompact_Icc (a:=(0:ℝ)) (b:=1)) (by
      intro x h
      apply transition_flat
      simp only [mem_Icc] at h
      grind)
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuous (c.continuous_deriv (by simp))
  have o (s x) (b : x ∉ closedBall a (R-s)) : front a R ε s x < 0 := by
    unfold front
    apply div_neg_of_neg_of_pos _ p
    exact sub_neg.mpr ((lt_of_not_ge (mt mem_closedBall.mpr b)).trans_le (radius_lo _ _ _))
  refine ⟨max 1 (C / ε),funWeight c cr f o hC⟩
where
  funWeight (c : ContDiff ℝ ∞ smoothTransition) (cr : ContDiff ℝ ∞ (radius a ε))
      (f : ∀ t, ContDiff ℝ ∞ (front a R ε t))
      (o : ∀ s x, x ∉ closedBall a (R-s) → front a R ε s x < 0)
      {C : ℝ} (hC : ∀ x, ‖deriv smoothTransition x‖ ≤ C) :
      Weight (mask a R ε) (rate a R ε) (max 1 (C / ε)) := by
    have d := c.differentiable (by simp)
    refine ⟨fun s => c.comp (f s),fun s => HasCompactSupport.intro (isCompact_closedBall a (R-s))
      (fun x b => smoothTransition.zero_of_nonpos (o s x b).le),
      fun s => (((c.continuous_deriv (by simp)).comp (f s).continuous).div_const ε).neg,
      fun s => HasCompactSupport.intro (isCompact_closedBall a (R-s)) ?_,?_,?_,?_,?_⟩
    · intro x b
      rw [rate,transition_flat (Or.inl (o s x b)),zero_div,neg_zero]
    · intro s x
      have r : HasDerivAt (fun t => front a R ε t x) ((-1)/ε) s :=
        (((hasDerivAt_id' s).const_sub R).sub_const _).div_const _
      simpa [Function.comp_def,mask,rate,div_eq_mul_inv] using
        (d _).hasDerivAt.comp s r
    · intro s x
      exact (Real.norm_of_nonneg (smoothTransition.nonneg _)).trans_le
        ((smoothTransition.le_one _).trans (le_max_left _ _))
    · intro s x
      rw [rate,norm_neg,norm_div,Real.norm_of_nonneg p.le]
      exact (div_le_div_of_nonneg_right (hC _) p.le).trans (le_max_right _ _)
    intro s x
    have l := norm_fderiv_le_of_lipschitz ℝ (x₀:=x) (radius_lip a ε)
    have q : HasFDerivAt (front a R ε s) (ε⁻¹ • (-fderiv ℝ (radius a ε) x)) x := by
      rw [show front a R ε s = ε⁻¹ • (fun y => R-s-radius a ε y) by
        funext y; simp [front,div_eq_inv_mul]]
      exact
        ((cr.differentiable (by simp) x).hasFDerivAt.const_sub (R-s)).const_smul ε⁻¹
    have y := ((d _).hasDerivAt.comp_hasFDerivAt x q).fderiv
    unfold rate
    rw [neg_le_neg_iff,gradient,LinearIsometryEquiv.norm_map]
    change ‖fderiv ℝ (smoothTransition ∘ front a R ε s) x‖ ≤ _
    rw [y,norm_smul,Real.norm_of_nonneg smoothTransition.monotone.deriv_nonneg]
    rw [norm_smul,norm_neg,norm_inv,Real.norm_of_nonneg p.le,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ ε⁻¹)).trans_eq
      (by simp)) smoothTransition.monotone.deriv_nonneg

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
