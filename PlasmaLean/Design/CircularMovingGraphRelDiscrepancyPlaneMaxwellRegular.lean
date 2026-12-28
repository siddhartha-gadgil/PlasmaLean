/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellSide

/-! # Bounds for planar Maxwell coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable {T : ℝ} {α β : Type*}
    [NormedAddCommGroup α] [MeasurableSpace α]
    [NormedAddCommGroup β] [MeasurableSpace β]

structure Regular (T : ℝ) (F : ℝ × ℝ → α) : Prop where
  meas : Measurable F
  bound : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ z, ‖F (t,z)‖ ≤ C

namespace Regular
variable {F : ℝ × ℝ → α} {G : ℝ × ℝ → β}

theorem prod (a : Regular T F) (b : Regular T G) :
    Regular T (fun z => (F z,G z)) := by
  obtain ⟨A,u⟩ := a.bound
  obtain ⟨B,v⟩ := b.bound
  exact ⟨a.meas.prodMk b.meas,max A B,fun t ht z => by
    rw [Prod.norm_def]; exact max_le_max (u _ ht z) (v _ ht z)⟩

theorem comp [BorelSpace α] [BorelSpace β] [ProperSpace α] (a : Regular T F) {g : α → β} (c : Continuous g) :
    Regular T (fun z => g (F z)) := by
  obtain ⟨A,u⟩ := a.bound
  obtain ⟨B,v⟩ := (isCompact_closedBall (0:α) A).exists_bound_of_continuousOn c.continuousOn
  exact ⟨c.measurable.comp a.meas,B,fun t ht z => v _ (mem_closedBall_zero_iff.mpr (u _ ht z))⟩

theorem constant (T : ℝ) (x : α) : Regular T (fun _ => x) :=
  ⟨measurable_const,‖x‖,fun _ _ _ => le_rfl⟩

theorem ofLine {J : ℝ × ℝ → ℝ} (j : Line.Bounded J) (T : ℝ) : Regular T J := by
  obtain ⟨C,u⟩ := j.2
  exact ⟨j.1,C,fun _ _ _ => u _⟩

theorem ofMode {I : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (σ : ℝ) (i : Line.Bounded I) (j : Line.Bounded J) (T : ℝ) :
    Regular T (Line.mode σ I J) := by
  obtain ⟨C,_,u⟩ := Line.mode_bound σ i j T
  exact ⟨Line.mode_meas σ i.1 j.1,C,u⟩

theorem fields {J : ℝ × ℝ → Space} {W : ℝ → Space} {D : ℝ}
    (w : Line.Incident W D) (j : Line.Current J) (T : ℝ) :
    Regular T (Line.electric W J) ∧ Regular T (Line.magnetic W J) := by
  have p := ofMode 1 (w.coord 1) (j 0) T
  have q := ofMode (-1) (w.neg_coord 1) (j 0) T
  have r := ofMode 1 (w.neg_coord 0) (j 1) T
  have s := ofMode (-1) (w.coord 0) (j 1) T
  have n := ofMode 0 (I:=0) ⟨measurable_const,0,by simp⟩ (j 2) T
  have h := (p.prod q).prod (r.prod s)
  constructor
  · exact (h.prod n).comp (g := fun y => Line.recoverE y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2)
      (by unfold Line.recoverE; fun_prop)
  exact h.comp (g := fun y => Line.recoverB y.1.1 y.1.2 y.2.1 y.2.2)
    (by unfold Line.recoverB; fun_prop)

theorem current {J : ℝ × ℝ → Space} (j : Line.Current J) (T : ℝ) : Regular T J := by
  have h := ((ofLine (j 0) T).prod ((ofLine (j 1) T).prod (ofLine (j 2) T))).comp
    (g := fun y => (!₂[y.1,y.2.1,y.2.2] : Space)) (by fun_prop)
  have e (z) : (!₂[J z 0,J z 1,J z 2] : Space) = J z := by
    ext i
    fin_cases i <;> simp
  simpa only [e] using h

end Regular

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
