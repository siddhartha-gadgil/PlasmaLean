/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionCoverage

/-! # Uniform square covers which preserve the toroidal angle -/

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


/-- The signed distance from the meridian plane at angle φ. -/
def transverse (φ : ℝ) (z : Space) := z 1 * cos φ - z 0 * sin φ

/-- A Lipschitz square over a physical image, retaining its azimuth up
to the opposite half-plane. No poloidal coordinate is prescribed. -/
def PolarCover (K : ℝ≥0) (T : Set Space) : Prop :=
  ∃ F : Plane → Space, LipschitzOnWith K F (Icc 0 (2*π) ×ˢ Icc 0 (2*π)) ∧
    T = F '' (Icc 0 (2*π) ×ˢ Icc 0 (2*π)) ∧
    ∀ q ∈ Icc 0 (2*π) ×ˢ Icc 0 (2*π), ∀ φ, transverse φ (F q) ^ 2 = r2 (F q) * sin (q.2-φ) ^ 2

variable {K L : ℝ≥0} {T : Set Space} {R z S w : ℝ → ℝ → ℝ}

theorem PolarCover.covered (c : PolarCover K T) : Covered K T := by
  obtain ⟨F,a,b,_⟩ := c
  exact ⟨F,a,b⟩

theorem angular_square (R z : ℝ → ℝ → ℝ) (q : Plane) (φ : ℝ) :
    transverse φ (torusMap R z q) ^ 2 = r2 (torusMap R z q) * sin (q.2-φ) ^ 2 := by
  simp [transverse,r2,Forms.torusMap,cylPoint,mul_pow,← mul_add,cos_sq_add_sin_sq,sin_sub]
  ring

theorem torus_polar (i : EmbeddedTorus R z) :
    ∃ K : ℝ≥0, PolarCover K (range (torusMap R z)) := by
  obtain ⟨K,lip,eq⟩ := torus_square i.toPeriodicC2Torus
  exact ⟨K,_,lip,eq,fun q _ => angular_square _ _ q⟩

theorem PolarCover.relabel (c : PolarCover K (range (torusMap R z)))
    (dom : range (torusMap R z) ⊆ domain) {g : Space → Space}
    (lip : LipschitzOnWith L g (range (torusMap R z)))
    (e : g ∘ torusMap R z = torusMap S w) :
    PolarCover (L*K) (range (torusMap S w)) := by
  obtain ⟨F,h,a,u⟩ := c
  have sub : MapsTo F (Icc 0 (2*π) ×ˢ Icc 0 (2*π)) (range (torusMap R z)) :=
    a.symm ▸ mapsTo_image _ _
  refine ⟨g ∘ F,lip.comp h sub,?_,?_⟩
  · rw [← e,range_comp,a]
    exact image_image g F _
  intro q hq φ
  obtain ⟨p,hp⟩ := sub hq
  have d : 0 < r2 (torusMap R z p) := dom (mem_range_self p)
  have s : sin (p.2-φ) ^ 2 = sin (q.2-φ) ^ 2 := by
    apply mul_left_cancel₀ d.ne'
    rw [← angular_square,hp,u q hq]
  rw [Function.comp_apply,← hp,show g (torusMap R z p) = _ from congrFun e p,
    angular_square,s]

theorem PolarCover.near (i : EmbeddedTorus R z)
    (c : PolarCover K (range (torusMap R z))) (dom : range (torusMap R z) ⊆ domain) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S w : ℝ → ℝ → ℝ}, EmbeddedTorus S w →
      C1Move (torusMap R z) (torusMap S w) δ →
      PolarCover (2*K) (range (torusMap S w)) := by
  obtain ⟨δ,pδ,k⟩ := surface_move i
  refine ⟨δ,pδ,?_⟩
  intro S w o close
  obtain ⟨g,lip,e⟩ := k o close
  exact c.relabel dom lip e

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
