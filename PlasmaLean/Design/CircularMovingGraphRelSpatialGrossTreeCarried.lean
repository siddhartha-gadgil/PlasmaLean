/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeVelocitySupport

/-! # Joint Borel momentum representatives and the lifetime convention -/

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

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}

theorem walk_meas (D : Set Space) :
    Measurable (fun z : ℝ × Tree.Path D => walk z.2 z.1) :=
  (eval_cont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).measurable

theorem sampler_meas (D : Set Space) (f : ℕ → ℝ → ℝ) (m : ∀ n, Measurable (f n)) :
    Measurable (fun z : ℝ × Tree.Path D =>
      limUnder atTop fun n => _root_.slope (walk z.2) z.1 (f n z.1)) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  simp only [slope_def_module]
  have k : Measurable (fun z : ℝ × Tree.Path D => f n z.1) := (m n).comp measurable_fst
  exact (((k.sub measurable_fst).inv).smul
    (((walk_meas D).comp (k.prodMk measurable_snd)).sub (walk_meas D))).stronglyMeasurable

def departing (i : Fin 4) (u : Tree.Path D) (t : ℝ) := invert i (outgoing (walk u) t)
def arriving (i : Fin 4) (u : Tree.Path D) (t : ℝ) := invert i (incoming (walk u) t)

theorem departing_meas (D : Set Space) (i : Fin 4) :
    Measurable (fun z : ℝ × Tree.Path D => departing i z.2 z.1) :=
  (invert_meas i).comp (sampler_meas D (fun n t => t + stepSize n)
    (fun _ => measurable_id.add measurable_const))

theorem arriving_meas (D : Set Space) (i : Fin 4) :
    Measurable (fun z : ℝ × Tree.Path D => arriving i z.2 z.1) :=
  (invert_meas i).comp (sampler_meas D (fun n t => t - stepSize n)
    (fun _ => measurable_id.sub measurable_const))

/-- Hold the initial outgoing and final incoming values outside the
lifetime. In particular the initial and terminal phase measurements
include the one-sided momentum at the corresponding endpoint. -/
def carried (i : Fin 4) (u : Tree.Path D) (t : ℝ) :=
  if t < birth u then departing i u (birth u)
  else if t < death u then departing i u t else arriving i u (death u)

def before (i : Fin 4) (u : Tree.Path D) (t : ℝ) :=
  if t ≤ birth u then departing i u (birth u)
  else if t ≤ death u then arriving i u t else arriving i u (death u)


theorem held_meas {Y : Type} [MeasurableSpace Y] {b e : Y → ℝ}
    {g f : Y → ℝ → Space} (mb : Measurable b) (me : Measurable e)
    (mg : Measurable (fun z : ℝ × Y => g z.2 z.1))
    (mf : Measurable (fun z : ℝ × Y => f z.2 z.1)) :
    Measurable (fun z : ℝ × Y => if z.1 < b z.2 then g z.2 (b z.2)
      else if z.1 < e z.2 then g z.2 z.1 else f z.2 (e z.2)) := by
  have m : Measurable (fun z : ℝ × Y => b z.2) := mb.comp measurable_snd
  have k : Measurable (fun z : ℝ × Y => e z.2) := me.comp measurable_snd
  have a : Measurable (fun z : ℝ × Y => g z.2 (b z.2)) := mg.comp (m.prodMk measurable_snd)
  have j : Measurable (fun z : ℝ × Y => f z.2 (e z.2)) := mf.comp (k.prodMk measurable_snd)
  exact Measurable.ite (measurableSet_lt measurable_fst m) a
    (Measurable.ite (measurableSet_lt measurable_fst k) mg j)

theorem carried_meas (D : Set Space) (i : Fin 4) :
    Measurable (fun z : ℝ × Tree.Path D => carried i z.2 z.1) :=
  held_meas (Y:=Tree.Path D) (b:=birth) (e:=death) (g:=departing i) (f:=arriving i)
    observable.begins observable.ends (departing_meas D i) (arriving_meas D i)


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
