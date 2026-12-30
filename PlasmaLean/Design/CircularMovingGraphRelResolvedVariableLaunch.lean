/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableMeasured

/-! # The initial magnetic discrepancy on a finite physical shell -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

theorem launch_exact (reg : Cuts.Regular D)
    (a : ∀ᵐ z ∂volume.restrict (shell k (SI.light*Λ) ρ ∩ D),
      r.system.B 0 z = B ((SI.light*Λ)⁻¹ • z)) :
    launchCost r k D ρ 0 := by
  let T := shell k (SI.light*Λ) ρ ∩ D
  have m : MeasurableSet T := (shell_meas k _ _).inter reg.op.measurableSet
  have j : r.system.B 0 - reference B (SI.light*Λ) (shell k (SI.light*Λ) ρ) =ᵐ[volume.restrict T]
      (0 : Space → Space) := by
    filter_upwards [ae_restrict_mem m,a] with z v e
    rw [Pi.sub_apply,Occupation.Variable.reference,indicator_of_mem v.1,e,sub_self]
    rfl
  have u : (∫ z in T, ‖(r.system.B 0 - reference B (SI.light*Λ)
      (shell k (SI.light*Λ) ρ)) z‖^2) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (integral_zero _ _)
    filter_upwards [j] with z e
    simp [e]
  exact ⟨(MemLp.zero).ae_eq j.symm,by rw [u,zero_div,zero_div]⟩

theorem launch_bound (r : Measurement d) (reg : Cuts.Regular D)
    (n : Window k i (SI.light*Λ) P ρ) {G : ℝ}
    (a : ∀ᵐ z ∂volume.restrict (shell k (SI.light*Λ) ρ ∩ D),
      ‖r.system.B 0 z - B ((SI.light*Λ)⁻¹ • z)‖ ≤ G) :
    launchCost r k D ρ
      (volume.real (shell k (SI.light*Λ) ρ ∩ D) * G^2 / (SI.light*Λ)^2) := by
  let T := shell k (SI.light*Λ) ρ ∩ D
  have m : MeasurableSet T := (shell_meas k _ _).inter reg.op.measurableSet
  have : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (measure_mono inter_subset_right) reg.bd.measure_lt_top).ne
  let f := r.system.B 0 - reference B (SI.light*Λ) (shell k (SI.light*Λ) ρ)
  have j : ∀ᵐ z ∂volume.restrict T, ‖f z‖ ≤ G := by
    filter_upwards [ae_restrict_mem m,a] with z v e
    rw [show f z = _ from Pi.sub_apply _ _ z,Occupation.Variable.reference,indicator_of_mem v.1]
    exact e
  have meas : Measurable f :=
    (r.field_meas 0).2.sub (reference_meas (shell_meas k _ _) (shell_field n))
  have w : MemLp f 2 (volume.restrict T) := MemLp.of_bound meas.aestronglyMeasurable G j
  have q := integral_mono_ae ((memLp_two_iff_integrable_sq_norm w.aestronglyMeasurable).mp w)
    (integrable_const (G^2)) (j.mono fun x h => pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [setIntegral_const,smul_eq_mul] at q
  have l := mul_pos light_pos d.length
  exact ⟨w,(div_le_div_of_nonneg_right q (pow_pos l 3).le).trans_eq
    (by rw [← div_mul_eq_div_div,show (SI.light*Λ)^3 = (SI.light*Λ)^2 * (SI.light*Λ) by ring])⟩

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
