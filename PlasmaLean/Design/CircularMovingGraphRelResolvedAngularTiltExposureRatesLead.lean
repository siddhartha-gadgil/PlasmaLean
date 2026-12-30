/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesSolve
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesPair

/-! # Leading radial response and the algebraic high frequency correction -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Rel.Mild.Pulse.Retarded.Tilt
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

def mode (n : ℕ) (i : Fin 6) : ℝ :=
  if i ∈ a.lost ∧ n ≠ 0 then 0 else 1

def lead (d : ℝ) (n : ℕ) (X : ℝ → Species.Phase → ℝ) (s : ℝ) (z : Species.Phase) :=
  solve a.k d (eigen n) X s z * a.mode n z.2.1

def aux (d : ℝ) (n : ℕ) (X : ℝ → Species.Phase → ℝ) (s : ℝ) (z : Species.Phase) :=
  X s z * ((1-a.mode n z.2.1) * Real.sqrt (square d z.2.2)^3 / eigen n)

theorem lead_radial (h : Radial X) (d : ℝ) (n : ℕ) : Radial (a.lead d n X) := by
  have w := solution a.k h d (eigen n)
  refine ⟨w.toProfile.mul (Y:=fun _ z => a.mode n z.2.1) (fun i => contDiff_const (c:=a.mode n i)),?_⟩
  intro t x i p p' e
  rw [lead,lead,w.constant _ _ _ _ _ e]

theorem aux_radial (h : Radial X) (d : ℝ) (n : ℕ) : Radial (a.aux d n X) := by
  refine ⟨h.toProfile.mul (Y:=fun _ z => (1-a.mode n z.2.1) *
    Real.sqrt (square d z.2.2)^3 / eigen n) (fun i => ?_),?_⟩
  · change ContDiff ℝ ∞ (fun z : ℝ × Space × Space =>
      (1-a.mode n i) * Real.sqrt (square d z.2.2)^3 / eigen n)
    exact (contDiff_const.mul ((power_smooth d).comp
      (show ContDiff ℝ ∞ (fun z : ℝ × Space × Space => z.2.2) by fun_prop))).div_const _
  intro t x i p p' e
  simp only [aux,h.constant _ _ _ _ _ e,square,e]

theorem initial_pair (h : Radial X) (d : ℝ) (n : ℕ) (b : Space) :
    a.Pair (packet (a.lead d n X) b n) (packet (a.aux d n X) b n) := by
  refine ⟨⟨(a.lead_radial h d n).toProfile.packet _ _,?_⟩,
    (a.aux_radial h d n).toProfile.packet _ _,?_,?_⟩
  · intro z
    simp [packet,lead,solve_start]
  · intro i j s x p p' e
    by_cases u : n = 0
    · subst n
      rw [packet,packet,(a.lead_radial h d 0).constant _ _ _ _ _ e,pow_zero,pow_zero]
    simp [packet,lead,mode,j,u]
  intro i j s x p
  simp [packet,aux,mode,j]

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
