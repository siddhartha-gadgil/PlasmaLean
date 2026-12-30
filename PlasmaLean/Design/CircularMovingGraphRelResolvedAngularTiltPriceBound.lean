/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPrices

/-! # Electric energy bounds valid at every rate -/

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


theorem field_gap_sq (h : FieldTotal A B K) : ‖A-B‖^2 ≤ K := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine Eq.trans_le ?_ h.bounds.2
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub A B] with z j
  rw [real_inner_self_eq_norm_sq,j,Pi.sub_apply]

/-- The amount K controls the field discrepancy integrated in code
coordinates, and is independent of all six angular strengths. -/
def ceiling (K : ℝ) : ℝ :=
  pressureUnit * SI.light^3 / 2 * (‖project‖^2 * K)

theorem unit_pos : 0 < pressureUnit * SI.light^3 / 2 := by
  norm_num [pressureUnit,Fusion.keV,SI.light]

theorem electric_bound (h : FieldsCompared d K) (i : t ∈ Icc (0:ℝ) 10) :
    electricJoules d t ≤ ceiling K := by
  let A := forced (field v d.width d.length) (fun s => -d.evolution.J s) t
  let B := field v d.width d.length
  have z : project B = 0 := launch_magnetic d
  rw [electricJoules,← projection_integral,ceiling]
  apply mul_le_mul_of_nonneg_left _ unit_pos.le
  calc ‖project A‖^2 = ‖project (A-B)‖^2 := by rw [map_sub,z,sub_zero]
       _ ≤ (‖project‖ * ‖A-B‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (project.le_opNorm _) _
       _ ≤ _ := by
         rw [mul_pow]
         exact mul_le_mul_of_nonneg_left (field_gap_sq (h t i)) (sq_nonneg _)

theorem joules_le (d : BalancedPulse b W S w Λ L F hi rate)
    (D : Set Space) (e : Space) (n : ‖e‖ = 1) (t : ℝ) :
    Sensor.joules d D e t ≤ electricJoules d t := by
  let A := forced (field v d.width d.length) (fun s => -d.evolution.J s) t
  have hi : Integrable (fun z => ‖readE (A z)‖^2) :=
    (memLp_two_iff_integrable_sq_norm (readE.comp_memLp A).aestronglyMeasurable).mp
      (readE.comp_memLp A)
  have le (z : Space) : ⟪e,readE (A z)⟫^2 ≤ ‖readE (A z)‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simpa only [n,one_mul] using abs_real_inner_le_norm e (readE (A z))) _
  apply mul_le_mul_of_nonneg_left _ unit_pos.le
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s:=D))
    (ae_of_all _ fun z => sq_nonneg _) hi)
  have h : Integrable (fun z => ⟪e,readE (A z)⟫^2) := by
    apply hi.mono' ((aestronglyMeasurable_const.inner (readE.comp_memLp A).aestronglyMeasurable).pow 2)
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le z
  exact integral_mono h.integrableOn hi.integrableOn le

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
