/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticWindow

/-! # Derivatives of the test where the collar mask is one -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain


open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ : ℝ} {F : Space → Space}
    {h : Space → ℝ} {s : Gross.Tree.Kinetic.State}

variable {m : Mask k} {r P V : ℝ}

variable {x : Space}

theorem height_deriv (m : Mask k) (a : ℓ⁻¹ • x ∈ k.strip (k.δ/2)) (v : Space) :
    fderiv ℝ (height m ℓ) x v = ⟪k.g (ℓ⁻¹ • x),ℓ⁻¹ • v⟫ := by
  have o := k.strip_subset (half_lt_self k.positive) a
  have d := (hasFDerivAt_id (𝕜:=ℝ) x).const_smul ℓ⁻¹
  have q := k.radial _ o
  have z : height m ℓ =ᶠ[𝓝 x] (k.h ∘ fun u => ℓ⁻¹ • u) :=
    (m.inside k.h a).comp_tendsto d.continuousAt
  rw [z.fderiv_eq,(q.comp x d).fderiv]
  rfl

theorem correction_deriv (m : Mask k) (i : Fin 4)
    (a : ℓ⁻¹ • x ∈ k.strip (k.δ/2)) (v : Space) :
    fderiv ℝ (correction m ℓ i) x v = (Collar.coupling i * ℓ)⁻¹ •
      fderiv ℝ (corrector B k.g) (ℓ⁻¹ • x) (ℓ⁻¹ • v) := by
  have o := k.strip_subset (half_lt_self k.positive) a
  have d := (hasFDerivAt_id (𝕜:=ℝ) x).const_smul ℓ⁻¹
  have q := (k.smooth _ o).hasFDerivAt
  have z := (m.inside (corrector B k.g) a).comp_tendsto d.continuousAt
  have y := ((q.comp x d).congr_of_eventuallyEq z).const_smul (Collar.coupling i * ℓ)⁻¹
  exact congrArg (fun f : Space →L[ℝ] Space => f v) y.fderiv

theorem guard_deriv (m : Mask k) (a : ℓ⁻¹ • x ∈ k.strip (k.δ/2)) :
    fderiv ℝ (guard m ℓ) x = 0 := by
  have d := (hasFDerivAt_id (𝕜:=ℝ) x).const_smul ℓ⁻¹
  have z : guard m ℓ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [d.continuousAt.eventually (m.on _ a)] with u e
    simp [guard,show m.η (ℓ⁻¹ • u) = 1 from e]
  rw [z.fderiv_eq]
  simp

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
