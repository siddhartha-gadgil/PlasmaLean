/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragRate

/-! # Verification of mark profiles for the depleting D–T pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

variable {u v : ℝ} {x : Draw}

theorem age_time (r : t ≤ 10) (h : u ∈ Ico 0 t) : t-u ∈ Icc 0 10 :=
  ⟨sub_nonneg.mpr h.2.le,(sub_le_self _ h.1).trans r⟩

theorem births_positive (h : x ∈ active a c) (t u : ℝ) : 0 < births z t x u := by
  have p := watch_mem (t-u)
  have m : 0 < Kernel.kernel c a.θ x.1 :=
    lt_of_le_of_ne (z.d.range _).1 (Ne.symm h)
  have j : 0 < z.u (watch (t-u)) x.1.1 := by linarith only [(z.d.fraction p x.1.1).1]
  have k : 0 < z.v (watch (t-u)) x.1.2 := by linarith only [(z.d.flip.fraction p x.1.2).1]
  exact mul_pos (by linarith only [z.d.scale.1] : 0 < 0.01*N/4)
    (mul_pos (mul_pos m j) k)

theorem births_increase (r : t ≤ 10) (x : Draw) : MonotoneOn (births z t x) (Ico 0 t) := by
  intro u h v k e
  have p := age_time r h
  have q := age_time r k
  have b := sub_le_sub_left e t
  have j : z.u (t-u) x.1.1 ≤ z.u (t-v) x.1.1 := survival_anti z.d _ q p b
  have l : z.v (t-u) x.1.2 ≤ z.v (t-v) x.1.2 := survival_anti z.d.flip _ q p b
  unfold births birthWeight Bath.Burn.events
  rw [watch_eq p,watch_eq q]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left j (z.d.range _).1) l ((z.d.dv _ p).2 _)
      (mul_nonneg (z.d.range _).1 ((z.d.du _ q).2 _)))
    (by linarith only [z.d.scale.1])

theorem birth_profiles (r : t ≤ 10) : Profiles (marks a c) t 1 (births z t) := by
  refine ⟨measurable_births z,?_⟩
  filter_upwards [ae_restrict_mem (μ:=trials a.ht) (measurable_active z)] with x h
  refine ⟨⟨fun u _ => births_positive z h _ u,births_increase z r x,?_⟩,
    fun u _ => (births_cap z t u x).2⟩
  have s := event_source z.d (outAlpha_measurable a.θ)
  have f : Continuous (births z t x) := (s.cont x).comp (continuous_const.sub continuous_id)
  exact f.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
