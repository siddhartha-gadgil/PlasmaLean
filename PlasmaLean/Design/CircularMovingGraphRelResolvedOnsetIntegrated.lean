/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetSplit

/-! # A velocity identity for the actual solution and the initial particle current -/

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
variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {k : Mode} {i : Fin 6}

include l

theorem integrated_split (j : R ≤ L) (p : ∀ i, 0 ≤ α i) (ht : 0 < t)
    {f : Species.Phase → ℝ} {x : Space} (u : Cell)
    (h : ∀ᵐ y ∂Species.μ, f (x,y) = u y)
    (s : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) L → u y = 0)
    (g : ∀ᵐ y ∂Species.μ, l.total (x,y) = launch Z q Y (x,y))
    (i : Integrable (fun y => l.total (x,y) • Species.weight masses (charges q) y) Species.μ)
    (k : MemLp (fun y => defect Z q Y α t f (x,y)) 2 Species.μ) :
    t⁻¹ • ((∫ y, u y • Species.weight masses (charges q) y ∂Species.μ)
      - ∫ y, l.total (x,y) • Species.weight masses (charges q) y ∂Species.μ) =
      (∫ y, angularChange Z q Y α t x y ∂Species.μ) + currentPart q L (defect Z q Y α t f) x := by
  rw [← integral_sub (flow_int masses_pos (charges q) u) i,← integral_smul,currentPart,
    ← integral_add (change_integral l p ht x).1 (section_bound q L k).1]
  apply integral_congr_ae
  filter_upwards [h,s,g] with y a b c
  rw [← a,c]
  exact velocity_split l j fun e => a.trans (b e)

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
