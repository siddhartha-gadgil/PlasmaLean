/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFamily
public import PlasmaLean.Design.CircularMovingGraphLayerCore

/-! # Uniform square covers under small changes of embedded surfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl


namespace Persist.GraphMetric.Conduction
open scoped NNReal
open Flights

/-- The cover is attached to the physical surface. The square's parameters
can be chosen independently of either of the field-line coordinates. -/
def Covered (K : ℝ≥0) (T : Set Space) : Prop :=
  ∃ F : Plane → Space, LipschitzOnWith K F (Icc 0 (2*π) ×ˢ Icc 0 (2*π)) ∧
    T = F '' (Icc 0 (2*π) ×ˢ Icc 0 (2*π))

theorem Covered.map {K L : ℝ≥0} {T : Set Space} {g : Space → Space}
    (cov : Covered K T) (h : LipschitzOnWith L g T) : Covered (L*K) (g '' T) := by
  obtain ⟨F,lip,rfl⟩ := cov
  exact ⟨g ∘ F,h.comp lip (mapsTo_image _ _),image_image g F _⟩

theorem torus_covered {R z : ℝ → ℝ → ℝ} (i : EmbeddedTorus R z) :
    ∃ K : ℝ≥0, Covered K (range (torusMap R z)) := by
  obtain ⟨K,lip,eq⟩ := torus_square i.toPeriodicC2Torus
  exact ⟨K,_,lip,eq⟩

/-- The required C¹ tolerance can depend on a poorly conditioned
parametrization. The final Lipschitz constant depends only on a cover of
the central image. This distinction matters when the central coordinates
depend on the amplitude. -/
theorem surface_move {R z : ℝ → ℝ → ℝ} (i : EmbeddedTorus R z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S w : ℝ → ℝ → ℝ}, EmbeddedTorus S w →
      C1Move (torusMap R z) (torusMap S w) δ →
      ∃ g : Space → Space, LipschitzOnWith 2 g (range (torusMap R z)) ∧
        g ∘ torusMap R z = torusMap S w := by
  obtain ⟨δ,pδ,bd⟩ := embedded_bound i one_pos
  refine ⟨δ,pδ,?_⟩
  intro S w o close
  obtain ⟨f,hf⟩ := descend i o
  have small : SmallOn (range (torusMap R z)) (torusMap R z) f δ := by
    constructor
    · rintro _ ⟨p,rfl⟩
      rw [hf]
      exact (close p).1
    intro p q
    rw [hf,hf,dist_eq_norm,dist_eq_norm]
    have a := i.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num)
    have b := o.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num)
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun u => torusMap S w u - torusMap R z u)
      (fun x _ => (b x).sub (a x)) _ convex_univ (mem_univ _) (mem_univ _)
    intro x _
    rw [fderiv_fun_sub (b x) (a x)]
    exact (close x).2
  have lip : LipschitzOnWith 2 (fun y => y + f y) (range (torusMap R z)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have d : dist (f x) (f y) ≤ 1 * dist x y := bd f small (x,y) ⟨hx,hy⟩
    exact (dist_add_add_le x (f x) y (f y)).trans (by norm_num; linarith)
  exact ⟨_,lip,by funext p; simp [hf]⟩

theorem Covered.near {K : ℝ≥0} {R z : ℝ → ℝ → ℝ} (i : EmbeddedTorus R z)
    (cov : Covered K (range (torusMap R z))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S w : ℝ → ℝ → ℝ}, EmbeddedTorus S w →
      C1Move (torusMap R z) (torusMap S w) δ →
      Covered (2*K) (range (torusMap S w)) := by
  obtain ⟨δ,pδ,k⟩ := surface_move i
  refine ⟨δ,pδ,?_⟩
  intro S w o close
  obtain ⟨g,lip,e⟩ := k o close
  have h := cov.map lip
  rwa [← range_comp,e] at h

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
