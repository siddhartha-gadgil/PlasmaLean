/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortEstimate

/-! # The momentum detector avoids the singular angular generator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

namespace Detector
variable {B E : Set Space} {u : Jet Phase} {g : Phase → ℝ} {n j : ℕ}

variable {r : ℝ} {c : Space}

theorem lap_vanish (p : 0 < r) (c y : Space) (g : 2*r ≤ |‖y‖ - ‖c‖|) :
    Bath.AngleTest.lap (bump p c) y = 0 := by
  have k (j : Fin 3) : Bath.AngleTest.curve (bump p c) j y = (fun _ => (0:ℝ)) := by
    funext s
    have eq : ‖Bath.turn s (j,true) y‖ = ‖y‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Bath.turn_norm_sq _ _ _)
    apply (bump p c).zero_of_le_dist
    change 2*r ≤ dist (Bath.turn s (j,true) y) c
    rw [dist_eq_norm]
    refine le_trans ?_ (abs_norm_sub_norm_le _ _)
    rw [eq]
    exact g
  simp [Bath.AngleTest.lap,k]

/-- Uniform in all momenta, including the origin. -/
theorem rotation_bound (p : 0 < r) (s : 4*r ≤ ‖c‖) :
    ∃ H > (0:ℝ), ∀ t ≥ (0:ℝ), ∀ y : Space,
      |(t / ‖y‖^3) * Bath.AngleTest.lap (bump p c) y| ≤ t * H := by
  let g := Bath.AngleTest.lap (bump p c)
  have a : Continuous g := Bath.AngleTest.lap_cont (bump p c).contDiff
  obtain ⟨C,k⟩ := (isCompact_closedBall (0 : Space) (‖c‖ + 2*r)).exists_bound_of_continuousOn
    a.continuousOn
  have l : 0 < (1 + |C|) / r^3 := by positivity
  refine ⟨_,l,?_⟩
  intro t h y
  by_cases e : 2*r ≤ |‖y‖ - ‖c‖|
  · rw [lap_vanish p _ _ e,mul_zero,abs_zero]
    exact mul_nonneg h l.le
  have m := abs_lt.mp (lt_of_not_ge e)
  have d : r ≤ ‖y‖ := by linarith
  have q : y ∈ closedBall (0:Space) (‖c‖ + 2*r) := by
    rw [mem_closedBall,dist_zero_right]
    linarith
  have b := k _ q
  rw [Real.norm_eq_abs] at b
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t / ‖y‖^3)]
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_left h (by positivity)
    (pow_le_pow_left₀ p.le d 3)) (b.trans (show C ≤ 1+|C| by linarith [le_abs_self C]))
    (abs_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

end Detector
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
