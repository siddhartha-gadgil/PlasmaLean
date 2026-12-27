/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionEquation
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointFieldLaw

/-! # A representative of the actual fields on the whole normal line -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

def signalE (z : ℝ × ℝ) := Line.electric H 0 z + (r.Y z).1

def signalB (z : ℝ × ℝ) := Line.magnetic H 0 z + (r.Y z).2

theorem signal_meas : Measurable (signalE r) ∧ Measurable (signalB r) := by
  let A := fun z : Space × Space =>
    Line.recoverE (z.1 1) (-z.2 1) (-z.1 0) (z.2 0) 0
  let C := fun z : Space × Space =>
    Line.recoverB (z.1 1) (-z.2 1) (-z.1 0) (z.2 0)
  have a : Continuous A := by
    unfold A Line.recoverE
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have c : Continuous C := by
    unfold C Line.recoverB
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have w : Measurable (fun z : ℝ × ℝ => (H (z.2-z.1),H (z.2+z.1))) :=
    (r.incident.1.comp (measurable_snd.sub measurable_fst)).prodMk
      (r.incident.1.comp (measurable_snd.add measurable_fst))
  have m := r.solution.lipschitz.choose_spec.continuous.measurable
  unfold signalE signalB
  simpa [Line.electric,Line.magnetic,Line.normal,Line.p₀,Line.p₁,
    Line.m₀,Line.m₁,Line.mode,Line.driven,A,C,Function.comp_def,Pi.add_def] using
    And.intro ((a.measurable.comp w).add m.fst) ((c.measurable.comp w).add m.snd)

theorem signal_bound (t : ℝ) (h : t ∈ Icc 0 T) (z : ℝ) :
    ‖signalE r (t,z)‖ ≤ D+drivenEnvelope e M P D T par ∧
      ‖signalB r (t,z)‖ ≤ D+drivenEnvelope e M P D T par := by
  have k := r.solution.controlled t h z
  rw [Prod.norm_def] at k
  obtain ⟨m,n⟩ := max_le_iff.mp k
  obtain ⟨f,g⟩ := Kinetic.incident_bound r.incident (t,z)
  exact ⟨(norm_add_le _ _).trans (add_le_add f m),(norm_add_le _ _).trans (add_le_add g n)⟩

theorem signal_eq : ∀ᵐ x ∂Planar.slab T,
    Line.electric H (normalCurrent r) x = signalE r x ∧
      Line.magnetic H (normalCurrent r) x = signalB r x := by
  filter_upwards [r.solution.identify] with x h
  rw [signalE,signalB,h]
  exact Line.split H (normalCurrent r) x

theorem signal_tested :
    Kinetic.Tested T e L d par (fun i p => angle i ‖p‖) (signalE r) (signalB r)
      (lineLaunch l r₀ Z) (linePhase r.b r.g) := by
  intro f hf φ a b m n u
  refine (r.endpoint f hf φ a b m n u).congr ?_ EventuallyEq.rfl EventuallyEq.rfl
  filter_upwards [signal_eq r] with x eq
  rw [← eq.1,← eq.2]
  rfl

theorem signal_limited (i : Fin 6) (t : ℝ) (h : t ∈ Icc 0 T) :
    Limited (lineField e (signalE r) (signalB r) i t) :=
  limited_velocity e i
    ((signal_meas r).1.comp (measurable_const.prodMk measurable_id))
    ((signal_meas r).2.comp (measurable_const.prodMk measurable_id))
    (fun z => (signal_bound r t h z).1) (fun z => (signal_bound r t h z).2)

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
