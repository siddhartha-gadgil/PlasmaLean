/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalancePair

/-! # Fixed collars and the winding-free neighbourhood of the wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p t : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}


/-- The same choice of small radius works for every point. The harmonic
winding hypothesis is only used on the indicated neighbourhood. -/
structure Tubes (P : Profiles J) (r : ℝ) : Prop where
  positive : 0 < r
  inside : cthickening (2*r) (closure (Mollifier.inside v)) ⊆ outsideRegion v
  apart : cthickening (2*r) (frontier (outsideRegion v)) ⊆ (closure (Mollifier.inside v))ᶜ
  wall : cthickening (2*r) (closure (outsideRegion v)) ⊆ v.W
  exterior : EqOn P.E (v.H+v.v.correction.Y) (cthickening (2*r) (closure (outsideRegion v)))
  winding : ∀ x ∈ closure v.W, HarmonicOnNhd v.H (ball x r)

theorem Profiles.tubes (P : Profiles J) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioc (0:ℝ) ε, Tubes P r := by
  obtain ⟨Ω,vac,sub,_⟩ := v.wall.pressure.2.2.1
  obtain ⟨a₁,p₁,g₁⟩ := v.v.dom.ci.exists_cthickening_subset_open v.v.dom.oo v.v.nested
  have n : frontier (outsideRegion v) ⊆ (closure (inside v))ᶜ := by
    intro x hx e
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (v.v.dom.oo.mem_nhds (v.v.nested e)))
  obtain ⟨a₂,p₂,g₂⟩ := (v.v.dom.co.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_cthickening_subset_open isClosed_closure.isOpen_compl n
  obtain ⟨a₃,p₃,g₃⟩ := v.v.dom.co.exists_cthickening_subset_open v.wall.wall.op v.wall.gap
  have t : closure (outsideRegion v) ⊆
      interior {x | P.E x = (v.H+v.v.correction.Y) x} :=
    fun _ h => mem_interior_iff_mem_nhds.mpr (P.exterior _ h)
  obtain ⟨a₄,p₄,g₄⟩ := v.v.dom.co.exists_cthickening_subset_open isOpen_interior t
  obtain ⟨a₅,p₅,g₅⟩ := v.wall.wall.cp.exists_cthickening_subset_open vac.isOpen
    (v.wall.wall.inside.trans (interior_subset.trans sub))
  refine ⟨min (min a₁ a₂) (min a₃ (min a₄ a₅))/2,
    half_pos (lt_min (lt_min p₁ p₂) (lt_min p₃ (lt_min p₄ p₅))),?_⟩
  intro r h
  have e : 2*r ≤ min (min a₁ a₂) (min a₃ (min a₄ a₅)) := by linarith [h.2]
  simp only [le_min_iff] at e
  obtain ⟨⟨a,b⟩,c,d,j⟩ := e
  refine ⟨h.1,(cthickening_mono a _).trans g₁,(cthickening_mono b _).trans g₂,
    (cthickening_mono c _).trans g₃,fun _ u => interior_subset (g₄ (cthickening_mono d _ u)),?_⟩
  intro x hx
  exact vac.harmonicOnNhd.mono ((ball_subset_thickening hx r).trans
    ((thickening_subset_cthickening _ _).trans
      ((cthickening_mono (show r ≤ a₅ by linarith [h.1]) _).trans g₅)))

theorem nearby {S : Set Space} (h : 0 < r) (i : x ∈ thickening r S) :
    ball x r ⊆ cthickening (2*r) S := by
  rw [two_mul]
  exact (ball_subset_thickening (thickening_subset_cthickening _ _ i) _).trans
    ((thickening_subset_cthickening _ _).trans (cthickening_cthickening_subset h.le h.le _))

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
