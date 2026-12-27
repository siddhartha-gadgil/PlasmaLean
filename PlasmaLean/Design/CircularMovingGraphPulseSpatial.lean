/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseQuadratic
public import PlasmaLean.Design.CircularMovingGraphPulseTransform

/-! # Nested magnetic cells at fixed field strength in a dilated device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.InteriorSeed

open CoilControl SmoothBoundary
open scoped Classical

variable {p : Poly} (s : InteriorSeed p)

open Liouville PlasmaLean.Design.ShapedWallSheet


def SpatialPair (o : InteriorSeed p) (B : Space → Space) (U : Set Space) : Prop :=
  ∃ R z S w, s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
    closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
    core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
    ∀ {ι : Type} [Finite ι] (a β : ι → ℝ) (δ : ℝ),
      (∀ i, a i ≠ 0) → (∀ i, 0 < β i) → 0 < δ →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, 0 < L ∧
        let BL := fun x => B (L⁻¹ • x)
        let D := fun x : Space => L • x
        (∀ μ φ ψ : ℝ, 0 < μ →
          EmbeddedCurrentFreeTransform μ BL
            {⟨L • R,L • z,s.ι,φ⟩,⟨L • S,L • w,o.ι,ψ⟩} 0 (1/3)) ∧
        closure (D '' core R z) ⊆ D '' core S w ∧
        range (torusMap (L • R) (L • z)) ⊆ D '' core S w ∧
        D '' core R z ⊂ D '' core S w ∧ closure (D '' core S w) ⊆ D '' U ∧
        ∀ i, ExitBelow BL (D '' core R z) (a i) (β i) 1 (c*L^2) δ ∧
          ExitBelow BL (D '' shell R z S w) (a i) (β i) 1 (c*L^2) δ

theorem PulsePair.spatial {s o : InteriorSeed p} {B : Space → Space} {U : Set Space}
    (h : s.PulsePair o B U) : s.SpatialPair o B U := by
  obtain ⟨R,z,S,w,i,j,dis,_,_,nest,inner,proper,cl,curr,_,_,_,_,_,_,_,_,_,_,_,go⟩ := h
  refine ⟨R,z,S,w,i,j,dis,nest,inner,proper,cl,?_⟩
  intro ι inst a β δ ha hb pd
  obtain ⟨c,pc,ev⟩ := go a β δ ha hb pd
  refine ⟨c,pc,?_⟩
  filter_upwards [ev] with L hL
  obtain ⟨pl,_,bound⟩ := hL
  refine ⟨pl,?_⟩
  intro BL D
  let E : Space ≃ₜ Space := Homeomorph.smul (isUnit_iff_ne_zero.mpr pl.ne').unit
  have closed (A : Set Space) : closure (D '' A) = D '' closure A :=
    (E.image_closure A).symm
  refine ⟨fun μ φ ψ pm => dilate_transform (curr μ φ ψ pm) pl,?_,?_,?_,?_,fun k =>
    ⟨dilate_exit pl (bound k).1,dilate_exit pl (bound k).2⟩⟩
  · rw [closed]
    exact image_mono nest
  · rw [range_dilate]
    exact image_mono inner
  · refine ⟨image_mono proper.1,fun sub => proper.2 ?_⟩
    intro x hx
    obtain ⟨y,hy,eq⟩ := sub (mem_image_of_mem D hx)
    exact E.injective (show E y = E x from eq) ▸ hy
  · rw [closed]
    exact image_mono cl

end Persist.InteriorSeed
end PlasmaLean.Circular.Construction.Flow
