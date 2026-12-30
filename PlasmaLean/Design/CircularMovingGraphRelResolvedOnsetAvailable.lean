/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetRead

/-! # Slice representatives of the measured weak solution -/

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
open Rel.Kernel.Local.Reaction
open Average (Spacetime)
open Angular

variable {A₁ : ℝ} {u₁ u₂ u₃ : Species.Phase → ℝ} {u₄ : ℕ → Species.Phase → ℝ}
open Discrepancy.Rays
variable {r : Measurement d}


def extracted (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) (n : ℕ) :=
  (⇑((d.evolution.run (d.evolution.z n)).f t))

def available (r : Measurement d) (t : ℝ) (g : Species.Phase → ℝ) :=
  MemLp g 2 Species.ν ∧
    (∀ᵐ z, ∀ᵐ m ∂Species.μ, g (z,m) = r.cells t z m) ∧ tested (extracted d t) g

theorem weak_representatives (r : Measurement d) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∃ g, available r t g := by
  filter_upwards [limit_state d,sampled_runs d,d.evolution.sample.allTimes,r.traces.slices,
    ae_restrict_mem measurableSet_Ioc] with t z p v u h
  obtain ⟨f,a,e,c⟩ := z
  refine ⟨f,a,?_,weak_slice a e p
    (Eventually.of_forall fun n => all_runs d h (d.evolution.z n)) v⟩
  filter_upwards [u,c] with x b j
  rw [b]
  exact j

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
