/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetQuartic

/-! # Uniform local launch-time estimate along regularized Maxwell fields -/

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

theorem local_time (R : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (fixed : forced A (fun _ => -V) t = A)
    (c : Continuous I) (h : ∀ z, ∀ᵐ x, ‖I z x‖ ≤ K) (pk : 0 ≤ K) :
    ‖localization 0 R (forced A I t - A)‖ ≤
      t * (Real.sqrt (volume.real (ball (0:Space) (R+1))) * K + ‖V‖) := by
  have q := local_stability (u:=A) (v:=A) (g:=I) (j:=fun _ => -V)
    0 R (show t ∈ Icc (0:ℝ) t from ⟨ht.1,le_rfl⟩) (c.intervalIntegrable 0 t)
    intervalIntegrable_const
  rw [fixed,sub_self,map_zero,norm_zero,zero_add] at q
  let k := Real.sqrt (volume.real (ball (0:Space) (R+1))) * K + ‖V‖
  refine q.trans (le_trans (b:=∫ _ in (0:ℝ)..t, k) ?_ ?_)
  · have m : Continuous (fun s => ‖localization 0 (R+t) (I s - -V)‖) :=
      ((localization _ _).continuous.comp (c.sub continuous_const)).norm
    refine intervalIntegral.integral_mono_on ht.1 (m.intervalIntegrable _ _)
      intervalIntegrable_const ?_
    intro s _
    rw [sub_neg_eq_add,map_add]
    exact (norm_add_le _ _).trans (add_le_add
      (CapLocal.local_cap _ (by linarith [ht.2]) pk (h s)) (localization_bound ..))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem blend_time {k : MaxwellGroup.Kernel} (p : k.UnitAt δ) (sm : δ ≤ 1) (R : ℝ) :
    ‖localization 0 R (k.blend A - B)‖ ≤
      ‖localization 0 (R+1) (A-B)‖ + ‖k.blend B - B‖ := by
  have q := MaxwellGroup.Kernel.local_blend p sm (MaxwellGroup.Kernel.local_id 0 (R+1) (A-B))
  have j : ‖localization 0 R (k.blend A - k.blend B)‖ ≤ ‖localization 0 (R+1) (A-B)‖ := by
    rw [← MaxwellGroup.Kernel.blend_sub,q]
    exact (localization_bound ..).trans (k.blend_le _ p)
  rw [show k.blend A - B = (k.blend A - k.blend B) + (k.blend B - B) by abel,map_add]
  exact (norm_add_le _ _).trans (add_le_add j (localization_bound ..))

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
