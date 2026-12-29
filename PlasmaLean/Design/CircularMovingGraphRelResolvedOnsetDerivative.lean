/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetMeasuredSplit

/-! # Obtaining a genuine right derivative from an almost-everywhere current -/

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

theorem recover {C : ℝ → MaxwellGroup.State}
    (h : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), t⁻¹ • (I t - V) = C t)
    (k : Tendsto C (𝓝[>] 0) (𝓝 B)) : CurrentSlope I V B := by
  refine ⟨fun t => V + t • C t,?_,k.congr' ?_⟩
  · filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t e p
    rw [← e,smul_inv_smul₀ p.1.ne',add_sub_cancel]
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : 0 < t := ht
  rw [add_sub_cancel_left,inv_smul_smul₀ p.ne']

def initialSlope {a : Preparation} (x : Zone a c 1) (q L : ℝ) (Y : Data) (α : Fin 6 → ℝ)
    (H : Species.Phase → ℝ) (z : Space) :=
  dipoleSlope x q Y α z + currentPart q L H z

def PhaseExpansion {a : Preparation} (x : Zone a c 1) (q : ℝ) (Y : Data) (α : Fin 6 → ℝ)
    (f : ℝ → Species.Phase → ℝ) (H : Species.Phase → ℝ) :=
  Tendsto (fun t => eLpNorm (quotient x q Y α f t - H) 2 Species.ν)
    (𝓝[>] 0) (𝓝 0)

theorem current_derivative (p : ∀ i, 0 ≤ α i) (m : Represents r f) (j : MemLp H 2 Species.ν)
    (e : PhaseExpansion x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α f H) :
    ∃ B : MaxwellGroup.State, ⇑B =ᵐ[volume]
        initialSlope x (chargeUnit ε) L (J.state w Λ (S (w/Λ))) α H ∧
      CurrentSlope dc.evolution.J (current₀ dc) B := by
  obtain ⟨U,h,a,k⟩ := angular_slope dc.profile.data p
  refine ⟨U 0 + toCurrent (chargeUnit ε) L H,?_,recover (measured_split p m j a) ?_⟩
  · filter_upwards [Lp.coeFn_add (U 0) (toCurrent (chargeUnit ε) L H),h,
      toCurrent_eq (chargeUnit ε) L j] with z u v w
    rw [u,Pi.add_apply,v,w,initialSlope]
  have z := moment_vanishes (chargeUnit ε) L (f:=fun t =>
    quotient x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α f t - H) e
  simpa only [add_zero] using k.add (z.const_add (toCurrent (chargeUnit ε) L H))

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
