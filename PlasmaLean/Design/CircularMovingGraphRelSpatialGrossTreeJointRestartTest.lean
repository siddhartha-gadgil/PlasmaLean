/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartFactor

/-! # Transport of the moment equation under the time factor -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


variable {R : ℝ} {g : Space → ℝ} {f : PhaseMoment.Field ℝ}

theorem tested_integrable (a : Major R f) (j : Continuous g) (k : HasCompactSupport g)
    (t : ℝ) : Integrable (fun z : Space × Space => scalar g z.1 (f t z.1 z.2))
      (volume.prod (PhaseMoment.cap R)) := by
  obtain ⟨b,i,h⟩ := a.bound
  have m : Measurable (fun z : Space × Space => f t z.1 z.2) :=
    a.meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have e : Measurable (fun z : Space × Space => scalar g z.1 (f t z.1 z.2)) :=
    (j.measurable.comp measurable_fst).mul m
  refine (integrable_prod_iff e.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun x => (scalar g x).integrable_comp (a.slice t x)
  refine ((j.norm.integrable_of_hasCompactSupport k.norm).mul_const
    (∫ p, b p ∂PhaseMoment.cap R)).mono'
    (StronglyMeasurable.integral_prod_right e.norm.stronglyMeasurable).aestronglyMeasurable ?_
  filter_upwards with x
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (i.const_mul ‖g x‖) ?_
  filter_upwards [h t x] with p hp
  change ‖‖g x * f t x p‖‖ ≤ _
  rw [norm_norm,norm_mul]
  exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

theorem timed_test {G : Type} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    [NormedSpace ℝ G] [CompleteSpace G] [SecondCountableTopology G]
    {w : PhaseMoment.Field G} (a : Major R w)
    {T : Space → G →L[ℝ] ℝ} (k : Continuous T) (l : HasCompactSupport T) :
    IntervalIntegrable (tested R w T) volume 0 10 := by
  have e : tested R w T = fun t => ∫ x, T x (PhaseMoment.mean R w t x) :=
    funext (a.test k l)
  rw [e]
  exact a.timed k l

def scaled {G : Type} [SMul ℝ G] (f : PhaseMoment.Field G) : PhaseMoment.Field G :=
  fun t x p => factor t • f t x p

def raised (f S : PhaseMoment.Field ℝ) : PhaseMoment.Field ℝ :=
  fun t x p => factor t * (S t x p + 3 * f t x p)

theorem scaled_test {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (R : ℝ) (w : PhaseMoment.Field G) (T : Space → G →L[ℝ] ℝ) (t : ℝ) :
    tested R (scaled w) T t = factor t * tested R w T t := by
  unfold PhaseMoment.tested scaled
  simp_rw [map_smul,smul_eq_mul]
  exact integral_const_mul _ _

theorem raised_test {S : PhaseMoment.Field ℝ} (a : Major R f) (b : Major R S)
    (j : Continuous g) (k : HasCompactSupport g) (t : ℝ) :
    tested R (raised f S) (scalar g) t = factor t *
      (tested R S (scalar g) t + 3 * tested R f (scalar g) t) := by
  have u := tested_integrable a j k t
  have v := tested_integrable b j k t
  unfold PhaseMoment.tested
  rw [← integral_const_mul (3:ℝ),← integral_add v (u.const_mul 3),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp [scalar,raised]
  ring

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
