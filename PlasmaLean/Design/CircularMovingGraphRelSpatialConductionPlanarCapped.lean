/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarCommon

/-! # Capped planar columns along the poloidal cut -/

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

variable (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    {α : Fin 6 → ℝ}

def CappedCut (e M P D Z L C : ℝ) (par : Parameters) (α : Fin 6 → ℝ) (φ : ℝ)
    (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc 0 (2*π), ∃ r : AtPoint w x y e M P D Z L par α (s,φ),
    r.first.C ≤ C ∧ r.last.C ≤ C ∧ F s = transverse w x y r

theorem CappedCut.current {F : ℝ → ℝ → ℝ} {φ : ℝ}
    (v : CappedCut w x y e M P D Z L C par α φ F) :
    CurrentCut w x y e M P D Z L par α φ F := by
  intro s hs
  obtain ⟨r,_,_,u⟩ := v s hs
  exact ⟨r,u⟩

theorem capped_exists (m : Shared x y M P) (ha : M ≤ par.A)
    (hz : 22 ≤ Z) (pos : ∀ i, 0 ≤ α i) (e φ : ℝ) :
    ∃ D C : ℝ, 0 ≤ C ∧ ∀ L, referenceCap e M P D 10 par ≤ L →
      ∃ F : ℝ → ℝ → ℝ, CappedCut w x y e M P D Z L C par α φ F := by
  obtain ⟨D,v⟩ := common_bound w φ
  obtain ⟨C,p,u⟩ := uniform_realization w.a.p par (by norm_num : (0:ℝ)<10)
    m.start ha m.reach e D (by linarith : 0 ≤ Z) pos
  refine ⟨D,C,p,?_⟩
  intro L large
  have run (s : ℝ) (hs : s ∈ Icc 0 (2*π)) :
      ∃ r : AtPoint w x y e M P D Z L par α (s,φ), r.first.C ≤ C ∧ r.last.C ≤ C := by
    have a := m.inner.fits (inventory x) e
    have b := m.outer.fits (inventory y) e
    obtain ⟨r,pr⟩ := u large a b (v s hs).1
    obtain ⟨t,pt⟩ := u large b (fits_vacuum (charges e) m.start.le P) (v s hs).2
    exact ⟨⟨r,t⟩,pr.le,pt.le⟩
  refine ⟨fun s => if h : s ∈ Icc 0 (2*π)
    then transverse w x y (run s h).choose else 0,?_⟩
  intro s hs
  exact ⟨_,(run s hs).choose_spec.1,(run s hs).choose_spec.2,dite_eq_left hs⟩

theorem bounded_speed (r : RegularMove Ψ) (j : CurvedFace) (a : EmbeddedTorus A B)
    (m : movedPoint Ψ j = torusMap A B) (φ : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ Icc 0 (2*π), ‖poloidal Ψ j (s,φ)‖ ≤ R := by
  obtain ⟨σ,o⟩ := oriented r j m
  have k : Continuous (fun s : ℝ => fderiv ℝ (torusMap A B) (s,φ) (1,0)) :=
    ((a.toPeriodicC2Torus.contDiff_torusMap.continuous_fderiv (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  obtain ⟨R,u⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2*π)).exists_bound_of_continuousOn
    k.continuousOn
  refine ⟨|R|,abs_nonneg _,?_⟩
  intro s hs
  rw [speed_eq a m o]
  exact (u s hs).trans (le_abs_self _)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
