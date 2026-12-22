/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCriterion

/-! # Transporting an interface frame through analytic coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric Filter Topology

theorem reframe {K X Y : Map3} (h : WallFrame K X Y)
    (ak : AnalyticOnNhd ℝ K univ) (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (ax : AnalyticOnNhd ℝ X univ) (ay : AnalyticOnNhd ℝ Y univ)
    {g f : Plane → Plane} (ag : AnalyticOnNhd ℝ g univ) (af : AnalyticOnNhd ℝ f univ)
    (gf : g ∘ f = id) (fg : f ∘ g = id)
    (imm' : ∀ z, Function.Injective (fderiv ℝ (K ∘ g) z)) :
    WallFrame (K ∘ g) (X ∘ g) (Y ∘ g) := by
  obtain ⟨U,V,_,_,u,v,det,_⟩ := h
  have lift (z v : Plane) :
      fderiv ℝ (K ∘ g) z (fderiv ℝ f (g z) v) = fderiv ℝ K (g z) v := by
    have e := fderiv_comp (g z) (show DifferentiableAt ℝ (K ∘ g) (f (g z)) from
      ((ak _ trivial).comp (ag _ trivial)).differentiableAt) (af _ trivial).differentiableAt
    rw [Function.comp_assoc,gf,Function.comp_id,show f (g z) = z from congrFun fg z] at e
    exact DFunLike.congr_fun e.symm v
  have c : AnalyticOnNhd ℝ (K ∘ g) univ := fun z _ => (ak _ trivial).comp (ag z trivial)
  obtain ⟨A,aa,a⟩ := wall_components c imm' (Y := X ∘ g)
    (fun z _ => (ax _ trivial).comp (ag z trivial))
    (fun z => ⟨_,(lift z (U (g z))).trans (u _)⟩)
  obtain ⟨B,ab,b⟩ := wall_components c imm' (Y := Y ∘ g)
    (fun z _ => (ay _ trivial).comp (ag z trivial))
    (fun z => ⟨_,(lift z (V (g z))).trans (v _)⟩)
  have nz (z) : A z ≠ 0 := by
    intro e
    have eq : U (g z) = 0 := imm _ (by rw [u,← Function.comp_apply (f := X) (g := g),
      ← a,e,map_zero,map_zero])
    exact det (g z) (by simp [InvariantGraph.area,eq])
  have sep (z) (l : ℝ) : B z ≠ l • A z := by
    intro e
    have eq : V (g z) = l • U (g z) := by
      apply imm _
      rw [v,map_smul,u]
      change (Y ∘ g) z = l • (X ∘ g) z
      rw [← b,e,map_smul,a]
    apply det (g z)
    simp [InvariantGraph.area,eq]
    ring
  refine ⟨A,B,aa,ab,a,b,fun z => frame_det (sep z) (nz z),?_,
    fun _ cp => wall_frame cp aa.continuous ab.continuous (fun z _ => sep z) (fun z _ => nz z)⟩
  intro d k x y z
  have r : fderiv ℝ (K ∘ g) (z+d) = fderiv ℝ (K ∘ g) z := by
    rw [← fderiv_comp_add_right,funext k]
  constructor
  · apply imm' z
    rw [a,← r,a,x]
  · apply imm' z
    rw [b,← r,b,y]

end Persist

end PlasmaLean.Circular.Construction.Flow
