/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphVariationTime
public import PlasmaLean.Design.CircularMovingGraphLayerGrid
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Bounding inner layers using covers of the frontier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville


variable {G : Vec3 → Vec3} {k : ℝ} {φ : ℝ → Phase → Phase} {U : Set Space}


open scoped NNReal ENNReal





theorem layer_cover {D : Set Space} (ne : D ≠ univ)
    {N : ℕ} (c : Fin N → Space) {t r : ℝ} (pos : 0 < t+r)
    (cov : frontier D ⊆ ⋃ j, ball (c j) r) :
    volume {x | x ∈ D ∧ infDist x Dᶜ ≤ t} ≤
      ENNReal.ofReal (N * ((t+r)^3 * (π*4/3))) := by
  have sub : {x | x ∈ D ∧ infDist x Dᶜ ≤ t} ⊆ ⋃ j, ball (c j) (t+r) := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := exists_mem_frontier_infDist_compl_eq_dist hx.1 ne
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cov hy)
    exact mem_iUnion.mpr ⟨j,mem_ball.mpr ((dist_triangle _ y _).trans_lt
      (add_lt_add_of_le_of_lt (eq.symm.le.trans hx.2) (mem_ball.mp hj)))⟩
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  simp only [EuclideanSpace.volume_ball_fin_three,tsum_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow pos.le]

theorem layer_of_square {D : Set Space} (op : IsOpen D) (bd : Bornology.IsBounded D)
    {R : ℝ} {K : ℝ≥0} {F : ℝ × ℝ → Space} (pr : 0 < R)
    (lip : LipschitzOnWith K F (Icc 0 R ×ˢ Icc 0 R))
    (sub : frontier D ⊆ F '' (Icc 0 R ×ˢ Icc 0 R)) :
    ∃ A : ℝ, 0 ≤ A ∧ LinearLayer D A := by
  let C := (R+1)^2 * ((K:ℝ)+2)^3 * (π*4/3)
  have pc : 0 ≤ C := by unfold C; positivity
  have ne : D ≠ univ := fun e => bd.isCompact_closure.ne_univ (by rw [e,closure_univ])
  refine ⟨max C (volume.real D),le_max_of_le_left pc,?_⟩
  intro t pt
  rcases pt.eq_or_lt with rfl|pos
  · have e : {x | x ∈ D ∧ infDist x Dᶜ ≤ 0} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact not_le.mpr ((op.isClosed_compl.notMem_iff_infDist_pos
        (nonempty_compl.mpr ne)).mp (notMem_compl_iff.mpr hx.1)) hx.2
    simp [e]
  by_cases ht : t ≤ 1
  · obtain ⟨N,c,card,cov⟩ := layer_grid pr lip pos ht
    apply (layer_cover ne c (t := t) (r := ((K:ℝ)+1)*t) (by positivity) (sub.trans cov)).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((R+1)^2/t^2) * ((t+((K:ℝ)+1)*t)^3 * (π*4/3)) := by gcongr
      _ = C*t := by unfold C; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) pt
  · have m : volume {x | x ∈ D ∧ infDist x Dᶜ ≤ t} ≤ volume D :=
      measure_mono fun _ hx => hx.1
    refine m.trans ?_
    rw [← ENNReal.ofReal_toReal bd.measure_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal ((le_max_right C (volume.real D)).trans
      (le_mul_of_one_le_right (le_max_of_le_left pc) (lt_of_not_ge ht).le))

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
