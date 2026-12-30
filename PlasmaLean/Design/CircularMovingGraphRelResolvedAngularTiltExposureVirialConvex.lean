/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialMean

/-! # Pointwise positivity and a lower comparison for the scalar projector -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

theorem quarter_cap (a : ∀ p, f p ∈ Icc (0:ℝ) K) (p : Space) :
    quarter f p ∈ Icc (0:ℝ) K := by
  unfold quarter Angular.average
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (a _).1) (by norm_num),?_⟩
  apply (div_le_iff₀ (by norm_num : 0 < (6:ℝ))).mpr
  refine le_trans (Finset.sum_le_sum (g:=fun _ => K) fun _ _ => (a _).2) ?_
  simp [Turn]
  linarith

theorem quarter_lower (a : ∀ p, 0 ≤ f p) (p : Space) (k : Turn) :
    f (Bath.turn (Real.pi/2) k p) ≤ 6 * quarter f p := by
  rw [quarter,Angular.average,mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0)]
  exact Finset.single_le_sum (f:=fun k => f (Bath.turn (Real.pi/2) k p))
    (fun _ _ => a _) (Finset.mem_univ k)

theorem scalar_cap (h : Angular.Split f) (even : ∀ p, f (-p) = f p)
    (a : ∀ p, f p ∈ Icc (0:ℝ) K) (p : Space) :
    Angular.part .scalar f p ∈ Icc (0:ℝ) K ∧
      f p ≤ 48 * Angular.part .scalar f p := by
  have m := quarter_cap a
  have b := quarter_cap m
  have j := quarter_lower (f:=f) (fun _ => (a _).1)
    (Bath.turn (Real.pi/2) (0,true) p) (0,false)
  have k := quarter_lower (f:=quarter f) (fun _ => (m _).1) p (0,true)
  have l : Bath.turn (Real.pi/2) (0,false) (Bath.turn (Real.pi/2) (0,true) p) = p := by
    ext i
    fin_cases i <;> simp [Bath.turn]
  rw [l] at j
  rw [scalar_mean h even]
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [(m p).1,(b p).1]
  · linarith only [(m p).2,(b p).2]
  linarith only [j,k,(m p).1]

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
