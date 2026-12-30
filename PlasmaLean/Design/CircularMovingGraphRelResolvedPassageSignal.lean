/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSpin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageOscillation

/-! # A bounded test at the inverse scattering length -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal


variable {B : Space → Space} {k : Collar B} {m : Mask k} {r : Patch k U}
    {ℓ V t a M L : ℝ} {s : Phase}

open Rapid

/-- The physical transition is probed on a scale of order 1/√t, where
t is the scattering strength clipped below at one. -/
def signal (r : Patch k U) (y : SI.System W) (i : Fin 4) (ℓ t : ℝ) :=
  gate y i (atScale r.η ℓ)
    (wave y i (height r.m ℓ) (ℓ * Real.sqrt t) (Rapid.test r.m ℓ i t y))

theorem smooth_height (m : Mask k) (c : Smooth k) (ℓ : ℝ) :
    ContDiff ℝ ∞ (height m ℓ) := atScale_mem (m.regular c.level) ℓ

theorem signal_mem (r : Patch k U) (c : Smooth k) (y : SI.System W)
    (i : Fin 4) (ℓ : ℝ) (p : 0 < t) :
    signal r y i ℓ t ∈ tests y i :=
  gate_mem (wave_mem (smooth_height _ c _) (test_mem _ _ _ _ _ c p))
    (atScale_mem r.smooth ℓ)

theorem signal_local (r : Patch k U) : Local (signal r y i ℓ t) (tsupport r.η) ℓ :=
  scale_local _ _

theorem signal_value (r : Patch k U) (y : SI.System W) (i : Fin 4) (ℓ t : ℝ) (s : Phase) :
    (signal r y i ℓ t).1 s = r.η (ℓ⁻¹ • s.2.1) *
      (Real.sin (ℓ * Real.sqrt t * height r.m ℓ s.2.1) +
        ℓ * Real.sqrt t * Real.cos (ℓ * Real.sqrt t * height r.m ℓ s.2.1) *
        (Rapid.weight i t s.2.2 * ⟪s.2.2,vector r.m ℓ s.2.1⟫)) := by
  unfold signal
  change _ * (wave _ _ _ _ _).1 s = _
  rw [wave_value,value,add_sub_cancel_left]
  rfl

theorem signal_deriv (r : Patch k U) (ℓ : ℝ) (x v : Space) :
    fderiv ℝ (atScale r.η ℓ) x v =
      fderiv ℝ r.η (ℓ⁻¹ • x) (ℓ⁻¹ • v) := by
  have j := (r.smooth.differentiable (by simp) (ℓ⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul ℓ⁻¹)
  exact congrArg (fun f : Space →L[ℝ] ℝ => f v) j.fderiv

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
