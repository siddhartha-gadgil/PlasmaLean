/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicRotation

/-! # Controlling the rotation defect of the two fuel hazards -/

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


variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : Fin 6 → Space → ℝ} {V : ℝ → Cell}

variable {Y D : ℝ → Space → ℝ} {i j : Fin 6} {k : Space × Space → ℝ} {M : ℝ}

theorem attenuation_gap (e : Action) (r : Track b s P Q u V)
    (w : Packet V j Y) (a : BoundedPair k M) (p : 0 ≤ M)
    (rot : ∀ x y, k (e x,e y) = k (x,y)) (t : ℝ) (ht : t ∈ Icc 0 10) (x : Space) :
    ‖attenuation b s V k j t (e x) - attenuation b s V k j t x‖ ≤
      M * (volume.real (closedBall (0:Space) Q) * ‖gap e Q w.smooth.continuous t‖) := by
  have f := (w.population r t ht).finite
  have h (y : Space) : hazard volume k (fun z => V t (j,z)) y = hazard volume k (Y t) y := by
    exact integral_congr_ae ((w.ae t ht).mono fun z g => congrArg (k (y,z) * ·) g)
  have g : hazard volume k (Y t) (e x) = hazard volume k (Y t ∘ e) x := by
    have l := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun y => k (e x,y) * Y t y)
    simp only [rot] at l
    exact l.symm
  have q := (s.theta b).bound t (V t)
  rw [attenuation,attenuation,← mul_sub,norm_mul,Real.norm_of_nonneg q.1,h,g,h]
  refine (mul_le_of_le_one_left (norm_nonneg _) q.2).trans ?_
  refine (a.hazard_lipschitz ?_ f x).trans (mul_le_mul_of_nonneg_left
    (gap_norm e Q w.smooth.continuous t (w.off r t ht)) p)
  exact (e.measurePreserving.integrable_comp f.1).mpr f

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
