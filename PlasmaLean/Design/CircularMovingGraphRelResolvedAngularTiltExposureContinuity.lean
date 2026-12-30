/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureCurrent
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailSignal

/-! # Strong continuity of the scaled current history -/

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


variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ : ℝ}

open Discrepancy.Comparison

def slopeAt (s : ℝ) :=
  correction (slow (chargeUnit ε) L) (fast (chargeUnit ε) L) (source d₀) s

theorem slope_cont : ContinuousOn (slopeAt d₀) (Ici 0) := by
  obtain ⟨B,h⟩ := damped d₀
  let f (s t : ℝ) := slow (chargeUnit ε) L (source d₀ (max 0 t)) +
    fast (chargeUnit ε) L (max 0 (s-t)) (source d₀ (max 0 t))
  have g : ContinuousOn (fun y : ℝ × ℝ => source d₀ (max 0 y.2)) univ :=
    h.source.comp (continuous_const.max continuous_snd).continuousOn fun _ _ => le_max_left ..
  have c : Continuous (Function.uncurry f) := continuousOn_univ.mp <|
    ((slow (chargeUnit ε) L).continuous.comp_continuousOn g).add
      (h.apply_cont (fun _ _ => le_max_left ..)
        (continuous_const.max (continuous_fst.sub continuous_snd)).continuousOn g)
  have j : Continuous (fun s => ∫ t in (0:ℝ)..s, f s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous c continuous_id'
  apply j.continuousOn.congr
  intro s p
  dsimp only
  rw [intervalIntegral.integral_of_le p,slopeAt,correction]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t m
  simp only [f,max_eq_right m.1.le,max_eq_right (sub_nonneg.mpr m.2)]

include d₀ in
theorem kernel_integrable {P : ℝ → PhaseHilbert} (c : ContinuousOn P (Icc 0 s)) :
    IntegrableOn (fun u => slow (chargeUnit ε) L (P u) +
      fast (chargeUnit ε) L (s-u) (P u)) (Ioc 0 s) := by
  obtain ⟨B,h⟩ := damped d₀
  have g := (continuous_const (y:=s)).sub (continuous_id' (X:=ℝ))
  have p : ∀ r ∈ Icc (0:ℝ) s, 0 ≤ s-r := fun _ a => sub_nonneg.mpr a.2
  exact (((slow (chargeUnit ε) L).continuous.comp_continuousOn c).add
    (h.apply_cont p g.continuousOn c)).integrableOn_Icc.mono_set Ioc_subset_Icc_self


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
