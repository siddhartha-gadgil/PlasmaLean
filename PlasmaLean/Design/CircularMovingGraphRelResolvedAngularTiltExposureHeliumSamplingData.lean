/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTestJoules

/-! # A fixed sequence of exposures with an interior accumulation point -/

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


namespace Helium
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

def sampleTime (m : ℕ) := 1 + 1/((m:ℝ)+1)

theorem sampleTime_mem (m : ℕ) : sampleTime m ∈ Ioc (1:ℝ) 2 := by
  unfold sampleTime
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  have l : (1:ℝ)/((m:ℝ)+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
  linarith only [l]

theorem sampleTime_pos (m : ℕ) : 0 < sampleTime m :=
  zero_lt_one.trans (sampleTime_mem m).1

theorem sampleTime_tendsto : Tendsto sampleTime atTop (𝓝[≠] (1:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun m => (sampleTime_mem m).1.ne'⟩
  unfold sampleTime
  simpa only [add_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add 1

def MissSample (Y : ℝ → ℝ) (N : ℕ) (y η : ℝ) : Prop :=
  ∀ H : ℝ, ∃ m ≤ N, let t := sampleTime m/y
                    η*(H*t^4) < |Y t - H*t^4|

variable {Y : ℝ → ℝ} {N : ℕ} {y η ρ H : ℝ}

theorem MissSample.smaller (h : MissSample Y N y η) (p : 0 < ρ) (q : ρ ≤ η) :
    MissSample Y N y ρ := by
  intro H
  obtain ⟨m,r,e⟩ := h H
  refine ⟨m,r,?_⟩
  dsimp only at e ⊢
  rcases lt_or_ge (H*(sampleTime m/y)^4) 0 with k|k
  · exact (mul_neg_of_pos_of_neg p k).trans_le (abs_nonneg _)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right q k) e

theorem MissSample.duration (h : MissSample Y N y η) (p : 0 < y)
    (j : Tritium.Fits Y H η T) : T < 2/y := by
  by_contra! k
  obtain ⟨m,_,u⟩ := h H
  exact u.not_ge (j _ ⟨div_pos (sampleTime_pos m) p,
    (div_le_div_of_nonneg_right (sampleTime_mem m).2 p.le).trans k⟩)

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
