/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarPair

/-! # A common field bound for all normal columns on a poloidal cut -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ}
    {F : Space → Space} {τ b c : ℝ}

private theorem triple_bound (w u v n : Space)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) (c : ‖n‖ = 1) :
    ‖!₂[⟪w,u⟫,⟪w,v⟫,⟪w,n⟫]‖ ≤ 2*‖w‖ := by
  have h (x : Space) (p : ‖x‖ = 1) : ⟪w,x⟫^2 ≤ ‖w‖^2 := by
    have k := norm_inner_le_norm w x (𝕜 := ℝ)
    rw [Real.norm_eq_abs,p,mul_one] at k
    exact sq_le_sq.mpr (k.trans (le_abs_self _))
  apply le_of_sq_le_sq _ (by positivity)
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  have k := h u a
  have l := h v b
  have m := h n c
  nlinarith

theorem column_bound (r : RegularMove Ψ) (j : CurvedFace) (s : EmbeddedTorus A B)
    (m : movedPoint Ψ j = torusMap A B) (φ : ℝ)
    (cf : ∀ q, ContinuousAt F (torusMap A B q)) :
    ∃ D : ℝ, ∀ z ∈ Icc 0 (2*π), ‖components Ψ j F (z,φ)‖ ≤ D := by
  have v : Continuous (fun z : ℝ => F (torusMap A B (z,φ))) := by
    have g : Continuous (fun q => F (torusMap A B q)) :=
      continuous_iff_continuousAt.mpr (fun q =>
        (cf q).comp s.toPeriodicC2Torus.contDiff_torusMap.continuous.continuousAt)
    exact g.comp (continuous_id.prodMk continuous_const)
  obtain ⟨D,u⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2*π)).exists_bound_of_continuousOn
    v.continuousOn
  refine ⟨2*D,?_⟩
  intro z hz
  obtain ⟨a,b,c,_⟩ := frame r j s m (z,φ)
  apply (triple_bound _ _ _ _ a b c).trans
  rw [m]
  exact mul_le_mul_of_nonneg_left (u z hz) (by norm_num)

variable (w : Device τ b)

theorem common_bound (φ : ℝ) :
    ∃ D : ℝ, ∀ z ∈ Icc 0 (2*π),
      Column.Incident D (step (components w.Ψ w.i w.v.F (z,φ))
        (components w.Ψ w.i w.v.G (z,φ))) ∧
      Column.Incident D (step (components w.Ψ w.o w.v.G (z,φ))
        (components w.Ψ w.o (w.H+w.v.correction.Y) (z,φ))) := by
  obtain ⟨C,p⟩ := column_bound w.wall.reg w.i w.v.dom.inner w.wall.first φ
    (F := w.v.F) (fun q => w.v.coreVac.contDiffOn.continuousOn.continuousAt
      (w.v.coreVac.isOpen.mem_nhds (w.v.dom.inside (mem_range_self q)).1))
  obtain ⟨D,q⟩ := column_bound w.wall.reg w.i w.v.dom.inner w.wall.first φ
    (F := w.v.G) (fun q => w.v.shellVac.contDiffOn.continuousOn.continuousAt
      (w.v.shellVac.isOpen.mem_nhds (w.v.dom.inside (mem_range_self q)).2))
  obtain ⟨E,r⟩ := column_bound w.wall.reg w.o w.v.dom.outer w.wall.last φ
    (F := w.v.G) (fun q => w.v.shellVac.contDiffOn.continuousOn.continuousAt
      (w.v.shellVac.isOpen.mem_nhds (w.v.dom.outside (mem_range_self q)).1))
  obtain ⟨J,s⟩ := column_bound w.wall.reg w.o w.v.dom.outer w.wall.last φ
    (F := w.H+w.v.correction.Y)
    (fun _ => (w.field_continuous.add w.v.correction.cy.continuous).continuousAt)
  refine ⟨max (max C D) (max E J),?_⟩
  intro z hz
  obtain ⟨g,h,j,k⟩ := tangential w (z,φ)
  refine ⟨incident g h ?_ ?_,incident j k ?_ ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (p z hz))
  · exact le_max_of_le_left (le_max_of_le_right (q z hz))
  · exact le_max_of_le_right (le_max_of_le_left (r z hz))
  · exact le_max_of_le_right (le_max_of_le_right (s z hz))

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
