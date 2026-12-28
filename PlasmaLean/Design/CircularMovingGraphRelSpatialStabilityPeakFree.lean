/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakLaunch

/-! # The free waves of a large constant field cancel exactly -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T e L C D K M P Z : ℝ} {par : Parameters} {d : Calibrated}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {v₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {Y : Screen} {l r : Seed (charges e)}


theorem local_incident_bound (W : ℝ → Space) (z : ℝ × ℝ)
    (i : ‖W (z.2-z.1)‖ ≤ D) (j : ‖W (z.2+z.1)‖ ≤ D) :
    ‖Line.electric W 0 z‖ ≤ D ∧ ‖Line.magnetic W 0 z‖ ≤ D := by
  open Line in
  have r : ‖Line.electric W 0 z‖^2 + ‖Line.magnetic W 0 z‖^2 =
      (‖Line.transverse (W (z.2 - z.1))‖^2 + ‖Line.transverse (W (z.2 + z.1))‖^2)/2 := by
    simp [Line.electric,Line.magnetic,recoverE,recoverB,p₀,m₀,p₁,m₁,Line.normal,Line.mode,Line.driven,
      Line.transverse,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    ring
  have a := (Line.transverse_bound _).trans (pow_le_pow_left₀ (norm_nonneg _) i 2)
  have c := (Line.transverse_bound _).trans (pow_le_pow_left₀ (norm_nonneg _) j 2)
  have v : ‖Line.electric W 0 z‖^2 + ‖Line.magnetic W 0 z‖^2 ≤ D^2 := by
    rw [r]
    linarith only [a,c]
  have p := (norm_nonneg _).trans i
  exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans v) p,
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans v) p⟩

theorem free_offset {W h : ℝ} {b : Space} {k : MaxwellGroup.Kernel}
    (v : MemLp (traceField axis W H) 2 volume) (u : k.UnitAt h)
    (bd : ∀ z, ‖H z - b‖ ≤ K) {t y : ℝ} (p : 0 ≤ t) (hx : |y|+t+h ≤ W) :
    let V := profile k (RelBackground.coilState v)
    ‖Line.electric V 0 (t,y)‖ ≤ K ∧
    ‖Line.magnetic V 0 (t,y) - Line.transverse b‖ ≤ K := by
  intro V
  rw [← Kinetic.offset_electric V b,← Kinetic.offset_magnetic V b]
  apply local_incident_bound
  · apply profile_offset v u bd
    have g := abs_sub y t
    rw [abs_of_nonneg p] at g
    exact (add_le_add_left g h).trans hx
  apply profile_offset v u bd
  have g := abs_add_le y t
  rw [abs_of_nonneg p] at g
  exact (add_le_add_left g h).trans hx

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
