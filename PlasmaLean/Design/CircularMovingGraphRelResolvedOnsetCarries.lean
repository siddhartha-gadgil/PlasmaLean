/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetHold

/-! # Holding the magnetic field fixed globally -/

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

theorem stationary {B₀ : Space → Space} (c : ContDiff ℝ 1 B₀)
    (e : ∀ᵐ x, A x = MaxwellGroup.magnetic (B₀ x))
    (j : ∀ᵐ x, V x = injection (fieldCurl B₀ x))
    (ht : 0 ≤ t) : forced A (fun _ => -V) t = A := by
  let Y := forced A (fun _ => -V) t - A
  have h (n : ℕ) : ∀ᵐ x, x ∈ ball (0:Space) n → Y x = 0 := by
    have a : localize 0 n Y = 0 := local_hold c e j ht n
    have b := localized 0 n Y
    rw [a] at b
    filter_upwards [b,Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with x p q hx
    rw [indicator_of_mem hx] at p
    exact p.symm.trans q
  apply sub_eq_zero.mp
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr h,Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with x z i
  obtain ⟨n,r⟩ := exists_nat_gt ‖x‖
  exact (z n (mem_ball_zero_iff.mpr r)).trans i.symm

/-- The matched launch current is the velocity moment of the actual
initial data, not an externally imposed surface source. -/
def Carries (d : BalancedPulse b W S w Λ L F hi rate) (V : MaxwellGroup.State) :=
  ∀ᵐ a, V a = Species.current masses (charges (chargeUnit ε)) masses_pos d.profile.data.total a

theorem Carries.curl (h : Carries d V) :
    ∀ᵐ a, V a = injection (fieldCurl (Traces.physical v w Λ) a) := by
  filter_upwards [h,Gaps.maxwell d.width d.length d.profile.data] with a i j
  exact i.trans j.2

theorem Carries.hold (h : Carries d V) (ht : 0 ≤ t) :
    forced (field v d.width d.length) (fun _ => -V) t = field v d.width d.length :=
  stationary (d.initial.field.of_le (by norm_num)) d.matching.2.1 h.curl ht

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
