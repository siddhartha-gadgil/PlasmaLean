/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumStrict

/-! # Transfer of the spectral sign to the actual two-body birth density -/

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

variable {D T g : Space → ℝ} {P : Parameters} {u : Cell}

theorem Weight.reading_eq (w : Weight f) (j : Space) (P : Parameters) (u : Cell)
    (d : feed P u 0 =ᵐ[Reaction.cap] D) (t : feed P u 1 =ᵐ[Reaction.cap] T) :
    reading (Reaction.density P Local.alpha u) j f =
      ∫ z, signed P D T j f z ∂incidentVolume := by
  obtain ⟨v,b,_⟩ := outlet_alpha.regular P u
  obtain ⟨C,h⟩ := w.probe_bound j
  have y := (scaledRate_bound P.hc P.q).gain_test (fun x =>
    mul_nonneg P.hq (accepted_range P.hc x).1)
    (feed_population P u 0) (feed_population P u 1) products_continuous.1
    (w.probe_meas j) h
  trans ∫ p, Reaction.density P Local.alpha u p * probe f j p
  · apply integral_congr_ae
    exact ae_of_all _ fun _ => mul_assoc _ _ _
  rw [Reaction.density,birth_test b,Reaction.law,y,count]
  trans ∫ z, signed P D T j f z ∂Reaction.cap.prod Reaction.cap
  · apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae d,
      Measure.quasiMeasurePreserving_snd.ae t] with z m n
    rw [signed,pairDensity,pairDensity,m,n]
    rfl
  rw [Reaction.cap,Measure.prod_restrict,← incoming_prod]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z g
  have v : pairDensity (scaledRate P.c P.q) D T z = 0 :=
    not_ne_iff.mp (fun e => g (pair_support P.c P.q D T e))
  simp only [signed,pairDensity,Pi.mul_apply] at v ⊢
  rw [mul_right_comm,v,zero_mul]

theorem Fuel.sign (a : Fuel D T g j) (h : 0 < P.q) (d : feed P u 0 =ᵐ[Reaction.cap] D)
    (t : feed P u 1 =ᵐ[Reaction.cap] T) : Sign (Reaction.density P Local.alpha u) j := by
  constructor
  · change reading _ _ lowBand < 0
    rw [lowBand_weight.reading_eq j P u d t]
    exact a.strict h
  intro f m b p e
  have w : Weight f := ⟨m,b,p,e⟩
  rw [w.reading_eq j P u d t,(a.reduction w P).2]
  exact integral_nonpos (a.reduced_nonpos w P)

theorem Sign.shift {G H : Space → ℝ} (s : Sign G j) (h : 0 < a)
    (e : ∀ᵐ p, H p = a * G p) : Sign H j := by
  have y (f : ℝ → ℝ) : reading H j f = a * reading G j f := by
    rw [reading,reading,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [e] with p z
    simp only [z,mul_assoc]
  constructor
  · rw [y]
    exact mul_neg_of_pos_of_neg h s.strict
  intro f m b p u
  rw [y]
  exact mul_nonpos_of_nonneg_of_nonpos h.le (s.low f m b p u)

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
