/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionWindow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionGradient

/-! # Admissible tests cancelling the streaming of a spatial cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

/-- The radial jet has no angular drift or angular cross term. -/
def radialJet (y : SI.System W) (i : Fin 4) (f : Space → ℝ) : Jet Kinetic.State :=
  (fun z => f z.2.2, fun z => fderiv ℝ f z.2.2 (lorentz y i z), 0)

theorem radial_mem (y : SI.System W) (i : Fin 4) {f : Space → ℝ}
    (h : ContDiff ℝ ∞ f)
    (u : ∀ p q : Space, ‖p‖ ^ 2 = ‖q‖ ^ 2 → f p = f q) :
    radialJet y i f ∈ tests y i := by
  have e : Kinetic.tensor y i 1 1 f = radialJet y i f := by
    ext z j
    · simp [Kinetic.tensor, pairRead, radialJet]
    · obtain ⟨t, x, p⟩ := z
      simp [Kinetic.tensor, radialJet, generator_si, SI.lap_zero u p, lorentz]
    have g : Bath.AngleTest.curve f j z.2.2 = fun _ => f z.2.2 := by
      funext t
      change f (Bath.turn t (j, true) z.2.2) = _
      exact u _ _ (Bath.turn_norm_sq ..)
    simp [Kinetic.tensor, radialJet, Kinetic.rotation, g]
  rw [← e]
  exact tensor_mem y i contDiff_const contDiff_const h

/-- The factor two is the eigenvalue of minus the spherical Laplacian
on the coordinate functions. Momentum is in keV/c and time in seconds. -/
def gain (α : ℝ) : ℝ := SI.light / (2 * α)

def corrected (y : SI.System W) (i : Fin 4) (χ : Space → ℝ) (α r P : ℝ) :
    Jet Kinetic.State :=
  scalar i χ + gain α • Jet.product (frequency y i) (radialJet y i (weight i r P))
    (Orbit.Magnetic.moment y i (direction χ))

theorem corrected_mem (y : SI.System W) (i : Fin 4) (s : ContDiff ℝ ∞ χ)
    (α : ℝ) (hr : 0 < r) (P : ℝ) :
    corrected y i χ α r P ∈ tests y i := by
  refine (tests y i).add_mem (scalar_mem y i s) ((tests y i).smul_mem _ ?_)
  exact (Kinetic.closed y i).mul _
    (radial_mem y i (weight_smooth i hr P) (weight_invariant i r P)) _
    (Orbit.Magnetic.moment_mem y i (direction_smooth s))

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
