/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarWeak

/-! # Null flux bounds for planar Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
variable {R : ℝ → ℝ} {L : ℝ}

private theorem bump_mass {x r : ℝ} (pr : 0 < r) (ψ : ContDiffBump x) (a : ψ.rIn = r/2) :
    r ≤ ∫ y, ψ y := by
  have i := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport (μ := volume)
  have e : (∫ y in closedBall x (r/2), ψ y) = r := by
    rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => (1:ℝ))
      (fun _ hy => ψ.one_of_mem_closedBall (by rwa [a])),setIntegral_const,
      Real.volume_real_closedBall (by positivity),smul_eq_mul]
    ring
  exact e.symm.le.trans (setIntegral_le_integral i (ae_of_all _ fun _ => ψ.nonneg))

private theorem bump_error (loc : LocallyIntegrable R volume)
    {x r : ℝ} (ψ : ContDiffBump x) (b : ψ.rOut = r) :
    |(∫ y, ψ y)*R x - (∫ y, ψ y*R y)| ≤ ∫ y in closedBall x r, ‖R y - R x‖ := by
  let D := closedBall x r
  have i : Integrable R (volume.restrict D) := loc.integrableOn_isCompact (isCompact_closedBall _ _)
  have j : Integrable (fun y => ψ y * R y) (volume.restrict D) :=
    i.bdd_mul ψ.continuous.aestronglyMeasurable (c := 1)
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs,abs_of_nonneg ψ.nonneg]; exact ψ.le_one)
  have f : Integrable (⇑ψ) (volume.restrict D) :=
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport (μ := volume)).integrableOn
  have z (y) (hy : y ∉ D) : ψ y = 0 :=
    ψ.zero_of_le_dist (by rw [b]; exact le_of_not_ge hy)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (f := fun y => ψ y * R y)
      (fun y hy => by rw [z y hy,zero_mul]),← integral_mul_const,← integral_sub (f.mul_const _) j,
      ← Real.norm_eq_abs]
  have ic : Integrable (fun _ => R x) (volume.restrict D) :=
    (locallyIntegrable_const _).integrableOn_isCompact (isCompact_closedBall _ _)
  apply norm_integral_le_of_norm_le (i.sub ic).norm
  filter_upwards with y
  rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg ψ.nonneg,norm_sub_rev,Pi.sub_apply]
  exact mul_le_of_le_one_left (norm_nonneg _) ψ.le_one

theorem ae_of_pair (loc : LocallyIntegrable R volume)
    (pair : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
      |∫ x, ψ x * R x| ≤ L*(∫ x, ψ x)) : ∀ᵐ x, |R x| ≤ L := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume loc 1] with x hx
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have lim := hx (l := 𝓝[>] (0:ℝ)) (fun _ => x) id tendsto_id
    (hr.mono fun r hr => mem_closedBall_self (by
      change 0 < r at hr
      simp [hr.le]))
  by_contra! bad
  have pos : 0 < (|R x|-L)/2 := by linarith
  obtain ⟨r,pr,small⟩ := (hr.and (lim.eventually (gt_mem_nhds pos))).exists
  change 0 < r at pr
  let ψ : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
  have a := bump_mass pr ψ rfl
  have d := bump_error loc ψ (r := r) rfl
  have p := pair ψ ψ.contDiff ψ.hasCompactSupport (fun _ => ψ.nonneg)
  have v := abs_sub_abs_le_abs_sub ((∫ y, ψ y)*R x) (∫ y, ψ y*R y)
  rw [abs_mul,abs_of_pos (pr.trans_le a)] at v
  change (⨍ y in closedBall x r, ‖R y - R x‖) < _ at small
  rw [setAverage_eq,Real.volume_real_closedBall pr.le,smul_eq_mul,inv_mul_lt_iff₀
    (by positivity)] at small
  nlinarith [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr bad.le)]

/-- Cap-independent essential estimate on a component of the final driven
characteristic field. Neither energy nor current needs a ray trace. -/
theorem driven {T A M C σ : ℝ} {U F J : ℝ × ℝ → ℝ}
    (pt : 0 ≤ T) (law : EnergyLaw T A M U F)
    (pc : 0 ≤ C) (bound : ∀ᵐ z ∂slab T, |J z| ≤ C*(U z-F z) ∧ |J z| ≤ C*(U z+F z))
    (sg : σ = 1 ∨ σ = -1) (tr : Transport T σ J R) (loc : LocallyIntegrable R volume) :
    ∀ᵐ x, |R x| ≤ C*(2*A*T + M*T^2) :=
  ae_of_pair loc (fun _ => current_pair pt law pc bound sg tr)

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
