/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFrame
public import PlasmaLean.Design.CircularWallComponents

/-! # The analytic frame on a pressure interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def WallFrame (K X Y : Map3) :=
  ∃ U V : Plane → Plane, AnalyticOnNhd ℝ U univ ∧ AnalyticOnNhd ℝ V univ ∧
    (∀ z, fderiv ℝ K z (U z) = X z) ∧ (∀ z, fderiv ℝ K z (V z) = Y z) ∧
    (∀ z, InvariantGraph.area (U z) (V z) ≠ 0) ∧
    (∀ d, (∀ z, K (z+d) = K z) → (∀ z, X (z+d) = X z) → (∀ z, Y (z+d) = Y z) →
      ∀ z, U (z+d) = U z ∧ V (z+d) = V z) ∧
    ∀ C : Set Plane, IsCompact C → ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ C, ∀ p : Plane →L[ℝ] ℝ, c * ‖p‖ ≤ |p (U z)| + |p (V z)|

theorem make_wall_frame {K X Y : Map3} (ak : AnalyticOnNhd ℝ K univ)
    (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (ax : AnalyticOnNhd ℝ X univ) (ay : AnalyticOnNhd ℝ Y univ)
    (tx : ∀ z, ∃ v, fderiv ℝ K z v = X z) (ty : ∀ z, ∃ v, fderiv ℝ K z v = Y z)
    (nz : ∀ z, X z ≠ 0) (gap : ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖Y z - l • X z‖) :
    WallFrame K X Y := by
  obtain ⟨U,au,u⟩ := wall_components ak imm ax tx
  obtain ⟨V,av,v⟩ := wall_components ak imm ay ty
  obtain ⟨c,pc,bd⟩ := gap
  have ne (z) : U z ≠ 0 := by
    intro e
    exact nz z (by rw [← u,e,map_zero])
  have h (z) (l : ℝ) : V z ≠ l • U z := by
    intro e
    have b := bd z l
    rw [← v,e,map_smul,u,sub_self,norm_zero] at b
    exact pc.not_ge b
  refine ⟨U,V,au,av,u,v,fun z => frame_det (h z) (ne z),?_,
    fun _ cp => wall_frame cp au.continuous av.continuous (fun z _ => h z) (fun z _ => ne z)⟩
  intro d k x y z
  have r : fderiv ℝ K (z+d) = fderiv ℝ K z := by rw [← fderiv_comp_add_right,funext k]
  constructor
  · apply imm z
    rw [u,← r,u,x]
  · apply imm z
    rw [v,← r,v,y]

end Persist

end PlasmaLean.Circular.Construction.Flow
