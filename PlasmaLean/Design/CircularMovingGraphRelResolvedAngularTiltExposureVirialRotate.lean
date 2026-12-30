/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialEven

/-! # The radial inverse-rate factor leaves zero magnetic turn integral -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

theorem turn_int (a : TestProfile H) (q : ℝ) (z B E : Space) :
    Integrable (fun p : Space => delayWeight p * turned H q z B E (1,p)) := by
  let Y := fun p : Species.Momentum =>
    ((0:Space),(delayWeight p.2 * mobility q E p) • Velocity.kick q B p)
  have c : Continuous Y := continuous_const.prodMk
    (((delay_cont.comp continuous_snd).mul (mobility_cont q E)).smul (kick_cont _ _))
  refine (Measure.ae_count_iff.mp (partial_integrable a z c).prod_right_ae 1).congr ?_
  filter_upwards with p
  have v : Y (1,p) = (delayWeight p * mobility q E (1,p)) •
      ((0:Space),Velocity.kick q B (1,p)) := by rw [Prod.smul_mk,smul_zero]
  rw [v,map_smul,smul_eq_mul,turned,mul_assoc]

theorem turn_vanish (a : TestProfile H) (q : ℝ) (z B E : Space)
    (even : ∀ p, H (z,1,-p) = H (z,1,p)) :
    (∫ p : Space, delayWeight p * turned H q z B E (1,p)) = 0 := by
  let f := fun p : Space => delayWeight p * turned H q z B E (1,p)
  have m : (fun p => f (-p)) = fun p => -f p := by
    funext p
    simp only [f,delayWeight,norm_neg,turned_flip a q z B E p even,mul_neg]
  have k := congrArg (fun g : Space → ℝ => ∫ p, g p) m
  change (∫ p, f (-p)) = ∫ p, -f p at k
  rw [integral_neg_eq_self,integral_neg] at k
  change (∫ p, f p) = 0
  linarith

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
