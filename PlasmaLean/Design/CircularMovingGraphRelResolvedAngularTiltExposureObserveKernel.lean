/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveSlow

/-! # The released tritium contribution is linear in the exposure -/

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

def slope (a : Rates) (q L : ℝ) (Z : PhaseHilbert) (s : ℝ) :=
  correction (a.restSlow q L) (a.restFast q L) (fun _ => Z) s

theorem freeze (a : Rates) (q L : ℝ) (Z : PhaseHilbert) (p : 0 ≤ s) :
    slope a q L Z s =
      correction (a.slow q L) (a.fast q L) (fun _ => retain Z) s +
      s • current q L (Z - retain Z) := by
  let f (t : ℝ) := a.slow q L (retain Z) + a.fast q L (s-t) (retain Z)
  let V := current q L (Z - retain Z)
  have c : ContinuousOn f (Icc (0:ℝ) s) :=
    continuousOn_const.add ((a.fast_cont q L (retain Z)).comp
      (continuous_const.sub continuous_id').continuousOn fun _ k => sub_nonneg.mpr k.2)
  have i : IntegrableOn f (Ioc (0:ℝ) s) := c.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have j : IntegrableOn (fun _ => V) (Ioc (0:ℝ) s) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have b := integral_add i j
  rw [setIntegral_const,Real.volume_real_Ioc_of_le p,sub_zero] at b
  unfold slope correction
  refine (integral_congr_ae ?_).trans b
  filter_upwards with t
  rw [freeze_fast,freeze_slow]
  unfold f V
  abel

theorem slope_cont (a : Rates) (q L : ℝ) (Z : PhaseHilbert) :
    ContinuousOn (slope a q L Z) (Ici 0) := by
  let f (s t : ℝ) := a.restSlow q L Z + a.fast q L (max 0 (s-t)) (retain Z)
  have k : ContinuousOn (fun z : ℝ × ℝ => a.fast q L (max 0 (z.1-z.2)) (retain Z)) univ :=
    (a.fast_cont q L (retain Z)).comp
      (continuous_const.max (continuous_fst.sub continuous_snd)).continuousOn
      (fun _ _ => le_max_left ..)
  have c : Continuous (Function.uncurry f) :=
    continuous_const.add (continuousOn_univ.mp k)
  have j : Continuous (fun s => ∫ t in (0:ℝ)..s, f s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous c continuous_id'
  apply j.continuousOn.congr
  intro s p
  dsimp only
  rw [intervalIntegral.integral_of_le p,slope,correction]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t m
  simp only [f,freeze_fast,max_eq_right (sub_nonneg.mpr m.2)]

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
