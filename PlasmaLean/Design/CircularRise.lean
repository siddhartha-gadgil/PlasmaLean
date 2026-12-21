/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformDirection

/-! # Uniform rise from an almost-everywhere directional estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology
open Fields Forms Contract
open scoped RealInnerProductSpace


theorem rise_along {F : ℝ × ℝ → ℝ} {C : NNReal} (lip : LipschitzWith C F)
    {V : ℝ × ℝ} {b : ℝ} (bd : ∀ q, DifferentiableAt ℝ F q → b ≤ fderiv ℝ F q V)
    (q : ℝ × ℝ) {s : ℝ} (ps : 0 ≤ s) :
    s*b ≤ F (q+s • V) - F q := by
  have ae : ∀ᵐ x ∂(volume.prod volume : Measure (ℝ × ℝ)),
      ∀ᵐ t : ℝ, DifferentiableAt ℝ F (x+t • V) := by
    apply (Measure.ae_ae_comm (p := fun (x : ℝ × ℝ) (t : ℝ) =>
      DifferentiableAt ℝ F (x+t • V)) ?_).mpr
    · exact Eventually.of_forall fun t =>
        (measurePreserving_add_right _ (t • V)).quasiMeasurePreserving.ae lip.ae_differentiableAt
    · exact (measurableSet_of_differentiableAt ℝ F).preimage
        (show Measurable (fun z : (ℝ × ℝ) × ℝ => z.1 + z.2 • V) by fun_prop)
  have cf := lip.continuous
  have closed : IsClosed {x | s*b ≤ F (x+s • V) - F x} :=
    isClosed_le continuous_const (by fun_prop)
  refine closure_minimal ?_ closed (Measure.dense_of_ae ae q)
  intro x hx
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight V
  let f := fun t : ℝ => F (x+t • V)
  have ac : AbsolutelyContinuousOnInterval f 0 s :=
    (lip.comp ((LipschitzWith.const x).add L.lipschitzWith)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hb : ∀ᵐ t : ℝ, b ≤ deriv f t := by
    change ∀ᵐ t : ℝ, DifferentiableAt ℝ F (x+t • V) at hx
    filter_upwards [hx] with t dt
    have d : HasDerivAt (fun u : ℝ => x+u • V) V t := by
      simpa using (((hasDerivAt_id' t).smul_const V).const_add x)
    have e : HasDerivAt f (fderiv ℝ F (x+t • V) V) t := dt.hasFDerivAt.comp_hasDerivAt t d
    rw [e.deriv]
    exact bd _ dt
  have h := intervalIntegral.integral_mono_ae ps (intervalIntegrable_const (c := b))
    ac.intervalIntegrable_deriv hb
  rw [ac.integral_deriv_eq_sub,intervalIntegral.integral_const] at h
  simpa [f] using h

end PlasmaLean.Circular.Construction.Flow
