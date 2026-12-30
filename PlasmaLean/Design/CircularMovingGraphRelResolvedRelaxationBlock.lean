/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationCap

/-! # Joint continuity of secant differences on the measured rim -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}
variable {η z : ℝ}
variable {m : ℝ → ℝ} {C j k U : ℝ}
open Sensor

def step (k x s : ℝ) := secant l x (1-x) s - secant l x (1-x) (s+k)

def block (k C : ℝ) :=
  (Icc (0:ℝ) 1 ×ˢ Icc k (C+k)) ×ˢ sphere (0:Space) 1

theorem compact_block (C k : ℝ) : IsCompact (block k C) :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere ..)

theorem block_ne (a : 0 ≤ C) (k : ℝ) : (block k C).Nonempty :=
  ⟨((0,k),Layer.axis 0), ⟨⟨le_rfl,zero_le_one⟩, ⟨le_rfl,le_add_of_nonneg_left a⟩⟩,
    mem_sphere_zero_iff_norm.mpr (Layer.unit_axis 0)⟩

theorem step_cont (g : 0 < k) (C : ℝ) (D : Set Space) :
    ContinuousOn (fun w : (ℝ × ℝ) × Space => ‖Sensor.probe D w.2 (step l k w.1.1 w.1.2)‖)
      (block k C) := by
  let A := block k C
  have aux (u : (ℝ × ℝ) × Space → ℝ) (b : Continuous u) (p : ∀ w ∈ A, 0 < u w) :
      ContinuousOn (fun w => secant l w.1.1 (1-w.1.1) (u w)) A := by
    have q : Continuous (fun w : (ℝ × ℝ) × Space => w.1.1) := continuous_fst.fst
    apply ContinuousOn.smul (b.continuousOn.inv₀ fun _ h => (p _ h).ne')
    apply ContinuousOn.add
    · exact (average_cont l 0).comp (b.mul q).continuousOn
        (fun w h => mul_nonneg (p _ h).le h.1.1.1)
    exact (average_cont l 2).comp (b.mul (continuous_const.sub q)).continuousOn
      (fun w h => mul_nonneg (p _ h).le (sub_nonneg.mpr h.1.1.2))

  have a := aux (fun w => w.1.2) continuous_fst.snd fun _ h => g.trans_le h.1.2.1
  have b := aux (fun w => w.1.2+k) (continuous_fst.snd.add continuous_const)
    fun _ h => add_pos (g.trans_le h.1.2.1) g
  exact (((probeFamily D).continuous.comp continuous_snd).continuousOn.clm_apply
    (a.sub b)).norm

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
