/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionSuperposition

/-! # A tagged momentum has a unique velocity within each species -/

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
open scoped ContDiff ENNReal

namespace Gross.Marks
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action
open Cuts.PhaseMoment


/-- Each mark consists of a thermal species and physical momentum. -/
abbrev Mark := Fin 4 × Space

def transportVelocity (m : Mark) := SI.speed m.1 m.2

theorem measurable_transportVelocity : Measurable transportVelocity := by
  have a : Measurable (fun i : Fin 4 => (⟨SI.speed i,
      (SI.speed_smooth i).continuous⟩ : C(Space,Space))) := measurable_of_finite _
  exact continuous_eval.measurable.comp ((a.comp measurable_fst).prodMk measurable_snd)

theorem speed_cap (m : Mark) : ‖transportVelocity m‖ ≤ SI.light :=
  SI.speed_le _ _

theorem speed_injective (i : Fin 4) : Function.Injective (SI.speed i) := by
  intro p q eq
  have h := SI.rest_pos i
  have a : Capped.speedField (SI.rest i) p = Capped.speedField (SI.rest i) q :=
    (smul_right_injective Space light_pos.ne') eq
  have k (x : Space) : ‖Capped.speedField (SI.rest i) x‖^2 =
      ‖x‖^2 / ((SI.rest i)^2 + ‖x‖^2) := by
    rw [Capped.speedField,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (Capped.shell_pos h x).le),mul_pow,inv_pow,
      Capped.shellEnergy,Real.sq_sqrt (by positivity),div_eq_inv_mul]
  have d := (k p).symm.trans ((congrArg (fun x : Space => ‖x‖^2) a).trans (k q))
  have r := (div_eq_div_iff (by positivity : (SI.rest i)^2 + ‖p‖^2 ≠ 0)
    (by positivity : (SI.rest i)^2 + ‖q‖^2 ≠ 0)).mp d
  have w : ‖p‖^2 = ‖q‖^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h.ne')
    linarith only [r]
  have b : Capped.shellEnergy (SI.rest i) p = Capped.shellEnergy (SI.rest i) q := by
    unfold Capped.shellEnergy
    rw [w]
  rw [Capped.speedField,Capped.speedField,b] at a
  exact (smul_right_injective Space (inv_ne_zero (Capped.shell_pos h q).ne')) a

theorem same_speed_null (R : ℝ) (i : Fin 4) (v : Space) :
    cap R {p | SI.speed i p = v} = 0 := by
  have h : Set.Subsingleton {p | SI.speed i p = v} :=
    fun _ hp _ hq => speed_injective i (Eq.trans hp (Eq.symm hq))
  unfold cap
  exact h.measure_zero _

end Gross.Marks

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
