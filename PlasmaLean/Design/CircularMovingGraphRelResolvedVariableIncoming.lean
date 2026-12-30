/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableRates

/-! # Uniform shell entries, counting both initial particles and later births -/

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

open Gross.Tree.Kinetic.Joint

open MeasureTheory.Measure

theorem law_finite (N P : ℝ) : ceilingLaw N P univ < ⊤ := by
  rw [ceilingLaw,smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top

def entryCap (M L N Q : ℝ) :=
  (ceilingLaw M L univ + 10 * ceilingLaw N Q univ).toReal

theorem entryCap_nonneg (M L N Q : ℝ) :
    0 ≤ entryCap M L N Q := ENNReal.toReal_nonneg

theorem created_ceiling {N Q : ℝ} (r : Measurement d) (h : BirthBound b L N Q)
    (D : Set Space) (m : MeasurableSet A) (i : Fin 4) :
    created D r.system i {s | s.2.1 ∈ A} ≤ volume (A ∩ D) * (10 * ceilingLaw N Q univ) := by
  have z : MeasurableSet {s : Gross.Tree.Kinetic.State | s.2.1 ∈ A} := m.preimage measurable_snd.fst
  rw [created_apply _ _ _ z]
  have j (t : ℝ) : (∫⁻ x in D, sourceSlice (r.system.u i) t x
      ((fun p => (t,x,p)) ⁻¹' {s : Gross.Tree.Kinetic.State | s.2.1 ∈ A})) ≤
      volume (A ∩ D) * ceilingLaw N Q univ := by
    rw [mul_comm (volume (A ∩ D)),← Measure.restrict_apply m,← lintegral_indicator_const m]
    apply lintegral_mono
    intro x
    by_cases k : x ∈ A
    · simp only [Set.preimage,Set.mem_ofPred_eq,k,Set.ofPred_true,indicator_of_mem]
      exact production_law r h i t x _
    simp [Set.preimage,k]
  refine (lintegral_mono j).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Ioc]
  norm_num
  rw [mul_assoc,mul_comm _ (10:ℝ≥0∞)]

theorem incoming_ceiling {N Q : ℝ} (r : Measurement d) (h : BirthBound b L N Q)
    (reg : Cuts.Regular D) (m : MeasurableSet A) (i : Fin 4)
    (g : Gross.Tree.Kinetic.Process D r.system i R) :
    R.real (arriving A) ≤ volume.real (A ∩ D) * entryCap (b.P.A+10*b.N) L N Q := by
  let Z := {s : Gross.Tree.Kinetic.State | s.2.1 ∈ A}
  have z : MeasurableSet Z := m.preimage measurable_snd.fst
  have e : Occupation.read A (1 : Space → ℝ≥0∞) = Z.indicator 1 := by
    funext s
    by_cases k : s.2.1 ∈ A <;> simp [Occupation.read,Z,k]
  have j := slice_ceiling r D m i (G:=1) measurable_const 0
  simp only [e,lintegral_indicator_one z,Pi.one_apply,lintegral_one] at j
  have a : volume (A ∩ D) < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_right) reg.bd.measure_lt_top
  change (R ((fun z => z first) ⁻¹' Z)).toReal ≤ _
  rw [← Measure.map_apply (measurable_pi_apply first) z,g.entries,add_apply,
    measureReal_def,entryCap,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_lt_top a (ENNReal.add_lt_top.mpr
    ⟨law_finite _ _,ENNReal.mul_lt_top (by norm_num) (law_finite _ _)⟩)).ne ?_
  rw [mul_add]
  exact add_le_add j (created_ceiling r h D m i)

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
