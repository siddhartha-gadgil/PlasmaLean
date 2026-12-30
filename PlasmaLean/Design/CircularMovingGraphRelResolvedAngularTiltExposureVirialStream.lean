/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialRow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialRotate

/-! # Inverse-rate current of streaming as a pressure divergence -/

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

theorem weighted_stream (a : TestProfile H) (q : ℝ) (z E : Space) (B : Space → Space)
    (even : ∀ p, H (z,1,-p) = H (z,1,p)) :
    (∫ p : Space, delayWeight p * (advect q 0 B H (z,1,p)*mobility q E (1,p))) =
      fieldDiv (stress q H E) z := by
  have c : Continuous (fun p => delayWeight p.2 • (streamRow q E p,(0:Space))) :=
    (delay_cont.comp continuous_snd).smul ((streamRow_cont _ _).prodMk continuous_const)
  have u := Measure.ae_count_iff.mp (partial_integrable a z c).prod_right_ae 1
  have k : Integrable (fun p : Space =>
      delayWeight p * Angular.derivative H (z,1,p) (streamRow q E (1,p),0)) := by
    refine u.congr ?_
    filter_upwards with p
    exact map_smul _ _ _
  simp_rw [advection q z E B,mul_add]
  rw [integral_add k (turn_int a q z (B z) E),turn_vanish a _ _ _ _ even,add_zero,
    stress_div a]

def row (d : BalancedPulse b W S w Λ L F hi rate) (E : Space) :=
  stress (chargeUnit ε) (resting d) E

theorem Off.divergence (h : Off d δ) (E : Space) :
    ∀ᵐ z, gasFraction v w Λ z ≤ δ →
      Sensor.direction E (static (chargeUnit ε) L (finalSource d) z) =
        -fieldDiv (row d E) z := by
  filter_upwards [static_read (finalSource d) E (chargeUnit ε) L,
    Measure.ae_ae_of_ae_prod (finalSource_ae d),h _ (resting_seed d)] with z l m n a
  rw [l,row,← weighted_stream (resting_test d) _ _ _ (magnetic v w Λ)
    (resting_even d z),← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards [species_ae m 1,species_ae (n a) 1] with p j e
  rw [j,drive,Pi.sub_apply,e,zero_sub]
  by_cases b : ‖p‖ ≤ L
  · simp only [inverseMask,ite_true,and_self,b,delayWeight,mobility,real_inner_comm _ E]
    ring
  rw [exterior _ _ _ (not_le.mp b)]
  ring

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
