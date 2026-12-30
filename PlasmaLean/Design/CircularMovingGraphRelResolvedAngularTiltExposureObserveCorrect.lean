/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveKernel
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveInsertion
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesTrialCorrect

/-! # The projected polynomial trial exactly represents the release response -/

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


namespace Observe

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

variable {G : Species.Phase → ℝ}

theorem correct (h : a.Pair X Y) (g : Profile (fun _ => G)) (f : a.rhs X Y = fun _ => G)
    (q L : ℝ) (p : 0 ≤ s) :
    slope a q L (pack G) s = current q L (pack (replace X G s)) := by
  have k := replace_pair h (G:=0) profile_zero
  have c : Profile (a.rhs (replace X 0) Y) := by
    rw [remove_eq h f]
    exact remove_profile g
  have e := k.correct c q L p
  rw [remove_eq h f] at e
  rw [freeze _ _ _ _ p,retain_pack g,e,insert_pack h.lead.toProfile g,map_add,map_smul,
    retain_pack g]

theorem integral_ok (a : Rates) (q L : ℝ) (Z : PhaseHilbert) (s : ℝ) :
    IntegrableOn (fun t => a.restSlow q L Z + a.restFast q L (s-t) Z) (Ioc (0:ℝ) s) := by
  simp only [freeze_fast]
  have c : ContinuousOn (fun t => a.restSlow q L Z + a.fast q L (s-t) (retain Z))
      (Icc (0:ℝ) s) :=
    continuousOn_const.add ((a.fast_cont q L (retain Z)).comp
      (continuous_const.sub continuous_id').continuousOn fun _ k => sub_nonneg.mpr k.2)
  exact c.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem contract (a : Rates) (q L t : ℝ) : ‖a.restFast q L t‖ ≤ ‖current q L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro Z
  exact ((current q L).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (((a.rest_rate_mask L
      (le_max_left (0:ℝ) t)).bound Z).trans_eq (one_mul _)) (norm_nonneg _))

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
