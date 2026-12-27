/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneSmoothed

/-! # Identification of a weak limit away from the initial interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsFiniteMeasure μ]
  {B h : ℝ} {a : Space}

open scoped RealInnerProductSpace

theorem l1_sq {d : P → ℝ} (q : MemLp d 2 μ) :
    (∫ p, ‖d p‖ ∂μ)^2 ≤ (∫ p, d p^2 ∂μ)*μ.real univ := by
  let u := q.norm.toLp _
  have i : MemLp (fun _ => (1:ℝ)) 2 μ := memLp_const _
  let w := i.toLp _
  have t (v : Lp ℝ 2 μ) : ‖v‖^2 = ∫ x, v x^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp [sq]
  have l : ⟪u,w⟫ = ∫ p, ‖d p‖ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [q.norm.coeFn_toLp,i.coeFn_toLp] with p a b
    change ⟪u p,w p⟫ = _
    rw [show u p = ‖d p‖ from a,show w p = 1 from b]
    simp
  have y := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) u w) 2
  rw [l,Real.norm_eq_abs,sq_abs,mul_pow,t,t] at y
  refine y.trans_eq (congrArg₂ (· * ·) ?_ ?_)
  · apply integral_congr_ae
    filter_upwards [q.norm.coeFn_toLp] with p a
    rw [show u p = ‖d p‖ from a,Real.norm_eq_abs,sq_abs]
  have e : (∫ x, w x ^ 2 ∂μ) = ∫ _ : P, (1:ℝ)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [i.coeFn_toLp] with p b
    simp only [w,b]
  simpa using e

theorem current_sq {d : P → ℝ} (q : MemLp d 2 μ)
    {V : P → Fiber} (bound : ∀ᵐ p ∂μ, ‖V p‖ ≤ B) :
    ‖∫ p, d p • V p ∂μ‖^2 ≤ (B^2 * μ.real univ) * ∫ p, d p^2 ∂μ := by
  have b : ‖∫ p, d p • V p ∂μ‖ ≤ ∫ p, ‖d p‖*B ∂μ := by
    refine norm_integral_le_of_norm_le ((q.integrable (by norm_num)).norm.mul_const B) ?_
    filter_upwards [bound] with p h
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  rw [integral_mul_const] at b
  refine (pow_le_pow_left₀ (norm_nonneg _) b 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (l1_sq q) (sq_nonneg B)).trans_eq (by ring)

/-- P may be a disjoint union of capped momentum spaces, one per species.
V includes charge, velocity and the inclusion into the electric coordinates. -/
structure CurrentLaw (μ : Measure P) (V : P → Fiber) (d : Space × P → ℝ) (J : Current)
    (B : ℝ) : Prop where
  bound : ∀ᵐ p ∂μ, ‖V p‖ ≤ B
  phase : MemLp d 2 (volume.prod μ)
  velocity : ∀ᵐ x, J x = ∫ p, d (x,p) • V p ∂μ

def massSq (μ : Measure P) (d : Space × P → ℝ) (x : Space) :=
  ∫ p, d (x,p)^2 ∂μ

def defect (μ : Measure P) (d : Space × P → ℝ) (a : Space) (r : ℝ) :=
  √(∫ x in ball a r, massSq μ d x)

namespace CurrentLaw
variable {V : P → Fiber} {d : Space × P → ℝ} {J : Current}
  (l : CurrentLaw μ V d J B)
include l

theorem control : ∀ᵐ x, ‖J x‖^2 ≤ (B^2 * μ.real univ) * massSq μ d x := by
  filter_upwards [l.velocity,l.phase.integrable_sq.prod_right_ae,
    l.phase.aestronglyMeasurable.prodMk_left] with x e i m
  rw [e]
  apply current_sq _ l.bound
  apply (memLp_two_iff_integrable_sq_norm ?_).mpr
  · simpa only [Real.norm_eq_abs,sq_abs] using i
  exact m

theorem current_L2 : MemLp (⇑J) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mpr
  refine (l.phase.integrable_sq.integral_prod_left.const_mul (B^2 * μ.real univ)).mono'
    ((Lp.aestronglyMeasurable _).norm.pow 2) ?_
  filter_upwards [l.control] with x h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h

theorem bound_force {k : MaxwellGroup.Kernel} (m : Mollifier k h)
    (a : Space) (r : ℝ) :
    ‖localization a r (-k.source J)‖ ≤ √(B^2 * μ.real univ) * defect μ d a (r+h) := by
  rw [map_neg,norm_neg]
  have b := l.current_L2
  let u := b.toLp _
  refine (m.source a r (J := J) (u := u) b.coeFn_toLp.symm).trans ?_
  have p : 0 ≤ B^2 * μ.real univ := mul_nonneg (sq_nonneg _) measureReal_nonneg
  rw [defect,← Real.sqrt_mul p]
  apply Real.le_sqrt_of_sq_le
  rw [local_norm,ballEnergy,← integral_const_mul]
  refine integral_mono_ae (sq_int u).integrableOn
    (l.phase.integrable_sq.integral_prod_left.integrableOn.const_mul _) ?_
  filter_upwards [ae_restrict_of_ae b.coeFn_toLp,ae_restrict_of_ae l.control] with x u₀ e
  rw [show u x = J x from u₀]
  exact e

end CurrentLaw

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
