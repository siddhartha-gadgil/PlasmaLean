/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetClosedSupport

/-! # Removing the auxiliary velocity cutoff from the current derivative -/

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
  {r : Measurement dc} {f : ℝ → Species.Phase → ℝ} {H : Species.Phase → ℝ}

theorem inherited (m : Represents r f)
    (e : PhaseExpansion x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α f H) :
    ∀ᵐ y ∂Species.ν, y ∈ exteriorSlab L → H y = 0 := by
  refine closed_support (g:=quotient x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α f) ?_ e
  filter_upwards [m] with t g
  have a := exterior_zero g.1 (L:=L) (by
    filter_upwards [g.2] with z j
    filter_upwards [j,r.traces.support t z] with p u v q
    exact u.trans (v q))
  obtain ⟨_,_,b⟩ := angular_cylinder dc.profile.data
  filter_upwards [a] with y h u
  have o : y.2.2 ∉ closedBall (0:Space) L := fun w => u ⟨trivial,w⟩
  have j := b (fun i z => α i/z^3) t y (fun w => o (closedBall_subset_closedBall (margin dc) w.2.2))
  simp [quotient,defect,h u,j.1]

theorem uncut_part (q : ℝ) (j : MemLp H 2 Species.ν)
    (h : ∀ᵐ y ∂Species.ν, y ∈ exteriorSlab L → H y = 0) :
    ∀ᵐ z, Integrable (fun u => H (z,u) • Species.weight masses (charges q) u) Species.μ ∧
      currentPart q L H z = ∫ u, H (z,u) • Species.weight masses (charges q) u ∂Species.μ := by
  filter_upwards [sections j,Measure.ae_ae_of_ae_prod h] with z i a
  have e : ∀ᵐ u ∂Species.μ, H (z,u) • cutoffWeight q L u =
      H (z,u) • Species.weight masses (charges q) u := by
    filter_upwards [a] with u k
    by_cases g : u ∈ CapLocal.slab L
    · rw [cutoffWeight,indicator_of_mem g]
    rw [k g,zero_smul,zero_smul]
  exact ⟨(section_bound q L i).1.congr e, integral_congr_ae e⟩

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
