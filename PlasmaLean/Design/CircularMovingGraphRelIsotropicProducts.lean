/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicCoupled

/-! # Isotropic laboratory product measures -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


open Rel.Kernel.Local Rel.Kernel.Local.Reaction

open Bath
open Rel.Kernel (Draw rotatePair rotate_cloud labW_rotate boost_rotate)

def Covariant (out : Outcome) :=
  ∀ e : Action, ∀ z : Draw, out (Rel.Kernel.turn e z).1 (Rel.Kernel.turn e z).2 = e (out z.1 z.2)

theorem alpha_covariant : Covariant alpha := by
  intro e z
  change alpha (rotatePair e z.1) (onDirections e z.2) = _
  simp only [alpha,labW_rotate]
  rw [← boost_rotate,map_smul]
  rfl

theorem neutron_covariant : Covariant neutron := by
  intro e z
  change neutron (rotatePair e z.1) (onDirections e z.2) = _
  simp only [neutron,labW_rotate]
  rw [← boost_rotate,map_neg,map_smul]
  rfl

theorem product_invariant (P : Parameters) {out : Outcome} (o : Channel out)
    (cov : Covariant out) {f g : Space → ℝ} (i : Continuous f) (j : Continuous g)
    (a : ∀ x y, ‖x‖ = ‖y‖ → f x = f y)
    (b : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) (e : Action) :
    MeasurePreserving e (gain volume volume (kernel P) out f g)
      (gain volume volume (kernel P) out f g) := by
  have m : MeasurePreserving (Rel.Kernel.turn e)
      (((volume : Measure Space).prod volume).prod Rel.Kernel.isotropic)
      (((volume : Measure Space).prod volume).prod Rel.Kernel.isotropic) :=
    (e.measurePreserving.prod e.measurePreserving).prod (Rel.Kernel.isotropic_preserving e)
  apply rotate_cloud e m o.continuous.measurable _ (cov e)
  · intro z
    change pairDensity (kernel P) f g (e z.1.1,e z.1.2) = pairDensity (kernel P) f g z.1
    rw [pairDensity,pairDensity,kernel_rotate]
    simp only [a _ _ (e.norm_map _),b _ _ (e.norm_map _)]
  · exact ((scaled_smooth P).continuous.mul
      ((i.comp continuous_fst).mul (j.comp continuous_snd))).measurable.comp measurable_fst

/-- Determinacy by compact tests needs no inverse-square moment. -/
theorem radial_density {μ : Measure Space} {f : Space → ℝ}
    (rot : ∀ e : Action, MeasurePreserving e μ μ)
    (cf : Continuous f) (sf : HasCompactSupport f)
    (tests : ∀ g : Space → ℝ, Continuous g → HasCompactSupport g →
      (∫ x, f x * g x) = ∫ x, g x ∂μ)
    (x y : Space) (h : ‖x‖ = ‖y‖) : f x = f y := by
  let R := (ℝ ∙ (x-y))ᗮ.reflection
  have e : R x = y := Submodule.reflection_sub h
  let g := f - f ∘ R
  have a : Continuous g := cf.sub (cf.comp R.continuous)
  have b : HasCompactSupport g := sf.sub (sf.comp_homeomorph R.toHomeomorph)
  have eq : (∫ p, f (R p) * g p) = ∫ p, g p ∂μ := by
    have i := tests (g ∘ R.symm) (a.comp R.symm.continuous) (b.comp_homeomorph R.symm.toHomeomorph)
    have j := R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding
      (fun p => f p * g (R.symm p))
    have k := (rot R.symm).integral_comp R.symm.toMeasurableEquiv.measurableEmbedding g
    simp only [LinearIsometryEquiv.symm_apply_apply] at j
    exact j.trans (i.trans k)
  have v : (∫ p, g p * g p) = 0 := by
    have i : Integrable (fun p => f p * g p) := (cf.mul a).integrable_of_hasCompactSupport (μ:=volume) sf.mul_right
    have j : Integrable (fun p => f (R p) * g p) := ((cf.comp R.continuous).mul a).integrable_of_hasCompactSupport (μ:=volume) b.mul_left
    have id (p : Space) : g p * g p = f p * g p - f (R p) * g p :=
      sub_mul _ _ _
    simp_rw [id]
    rw [integral_sub i j,eq,tests g a b,sub_self]
  by_contra u
  have w : g x ≠ 0 := sub_ne_zero.mpr (by simpa only [Function.comp_apply,e] using u)
  exact (integral_pos_of_integrable_nonneg_ne_zero (a.mul a)
    ((a.mul a).integrable_of_hasCompactSupport b.mul_right)
    (fun _ => mul_self_nonneg _) (mul_ne_zero w w)).ne' v

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
