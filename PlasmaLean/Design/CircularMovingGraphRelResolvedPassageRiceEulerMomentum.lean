/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerOneWay

/-! # Moment reduction on the complete pulse -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

variable {k : Preparation}

theorem phase_fubini (x : Zone k c 1) (i : Fin 4) {g : ℝ × Space → ℝ}
    (c : Continuous g) : (∫ t in block x i, Gross.density x i t * g t) =
      ∫ t in I, ∫ p, g (t,p) ∂Gross.phase x i t := by
  have z (t : ℝ × Space) (e : t ∉ tsupport (Gross.density x i)) :
      Gross.density x i t * g t = 0 := by
    have a : Gross.density x i t = 0 := by
      by_contra h
      exact e (subset_tsupport _ h)
    rw [a,zero_mul]
  have h : Integrable (fun t => Gross.density x i t * g t) volume := ((Gross.density_cont x i).mul c).integrable_of_hasCompactSupport
    (μ:=volume) (Gross.density_support x i).mul_right
  rw [Measure.volume_eq_prod] at h
  rw [block,← Measure.restrict_restrict (isClosed_tsupport _).measurableSet,
    setIntegral_eq_integral_of_forall_compl_eq_zero z,
    Measure.volume_eq_prod,setIntegral_prod _ h.integrableOn,Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have u : Continuous (fun p : Space => Gross.density x i (t,p)) :=
    (Gross.density_cont x i).comp (continuous_const.prodMk continuous_id)
  rw [Gross.phase,integral_withDensity_eq_integral_toReal_smul
    u.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [ENNReal.toReal_ofReal (Gross.density_nonneg x i ht p),smul_eq_mul]

theorem Chart.angular_first (j : Chart A X) (x : Zone k c 1)
    (i : Fin 4) (σ : ℝ) :
    j.positive x i σ =
      ∫ q in Gross.angles, ∫ t in I, ∫ p, ‖Gross.normal X q‖ *
        max (j.speed i σ ((t,p),q)) 0 ∂Gross.phase x i t := by
  have h : Continuous (fun z => faceWeight x X i z * max (j.speed i σ z) 0) :=
    (faceWeight_cont x i j.smooth).mul (j.speed_cont.max continuous_const)
  have a := incident_int (block_compact x i) h
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at a
  rw [positive,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ a]
  apply integral_congr_ae
  filter_upwards with q
  have c : Continuous (fun t : ℝ × Space => ‖Gross.normal X q‖ * max (j.speed i σ (t,q)) 0) :=
    continuous_const.mul ((j.speed_cont.comp
      (continuous_id.prodMk continuous_const)).max continuous_const)
  rw [← phase_fubini x i c]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [faceWeight]
  rw [mul_assoc]

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
