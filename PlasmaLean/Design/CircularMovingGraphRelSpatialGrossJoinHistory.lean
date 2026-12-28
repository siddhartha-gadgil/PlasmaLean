/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinExhaust

/-! # Measurable finite histories of segment draws -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory


/-- A finite sequence encoded by its length and a padded stream.
The first two coordinates are the current and initial points. -/
abbrev Trail (Z Y : Type) := Z × Z × ℕ × (ℕ → Y)

abbrev Trial (Z Y : Type) := Trail Z Y × Y × Bool

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable {y₀ : Y}

def seed (y₀ : Y) (z : Z) : Trail Z Y := (z,z,0,fun _ => y₀)

def length (h : Trail Z Y) := h.2.2.1

def entry (h : Trail Z Y) (n : ℕ) := h.2.2.2 n

def extend (e : Y → Z) (p : Trial Z Y) : Trail Z Y :=
  (e p.2.1,p.1.2.1,length p.1 + 1,
    fun n => if n = length p.1 then p.2.1 else entry p.1 n)

def unfinished (Z Y : Type) : Set (Trial Z Y) := Prod.snd ⁻¹' more Y

theorem measurable_unfinished : MeasurableSet (unfinished Z Y) :=
  measurable_more.preimage measurable_snd

theorem seed_meas (y₀ : Y) : Measurable (seed (Z:=Z) y₀) :=
  measurable_id.prodMk (measurable_id.prodMk (measurable_const.prodMk measurable_const))

theorem length_meas : Measurable (length (Z:=Z) (Y:=Y)) :=
  measurable_snd.snd.fst

theorem entry_meas (n : ℕ) : Measurable (fun h : Trail Z Y => entry h n) :=
  measurable_snd.snd.snd.eval

theorem extend_meas (m : Measurable e) : Measurable (extend e) := by
  apply (m.comp measurable_snd.fst).prodMk
  apply measurable_fst.snd.fst.prodMk
  apply ((length_meas.comp measurable_fst).add measurable_const).prodMk
  apply Measurable.of_eval
  intro n
  exact Measurable.ite (measurableSet_eq_fun measurable_const (length_meas.comp measurable_fst))
    measurable_snd.fst ((entry_meas _).comp measurable_fst)

omit [MeasurableSpace Z] [MeasurableSpace Y] in
theorem entry_old (e : Y → Z) (p : Trial Z Y) {n : ℕ} (l : n < length p.1) :
    entry (extend e p) n = entry p.1 n := ite_eq_right l.ne

omit [MeasurableSpace Z] [MeasurableSpace Y] in
theorem entry_new (e : Y → Z) (p : Trial Z Y) :
    entry (extend e p) (length p.1) = p.2.1 := ite_eq_left rfl

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
