/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDeviceAmpere

/-! # Lipschitz squared jump extensions on fixed reference tubes -/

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

structure Squared (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  compact : HasCompactSupport f
  nonnegative : ∀ x, 0 ≤ f x

theorem squared {X : Space → Space} (c : ContDiff ℝ 1 X) (k : HasCompactSupport X) :
    Squared (fun x => ‖X x‖^2) :=
  ⟨c.norm_sq ℝ,k.comp_left (g:=fun z => ‖z‖^2) (by simp),fun _ => sq_nonneg _⟩

theorem Squared.lipschitz {f : Space → ℝ} (h : Squared f) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Space, ‖f y-f x‖ ≤ K * ‖y-x‖ :=
  bounded_slope h.smooth h.compact

theorem Squared.uniform {f : Space → ℝ} (h : Squared f) :
    ∃ K : ℝ, 0 < K ∧ ∀ M ≥ K, Extension M f := by
  obtain ⟨B,b⟩ := h.smooth.continuous.bounded_above_of_compact_support h.compact
  refine ⟨max 1 B,lt_max_of_lt_left zero_lt_one,?_⟩
  intro M m
  exact ⟨h.smooth.continuous,fun x => ⟨h.nonnegative x,(le_abs_self _).trans
    ((b x).trans ((le_max_right _ _).trans m))⟩⟩

/-- The inner formula can be kept on all of space. The outer formula
is kept on an entire fixed tube of radius one in reference coordinates,
with a smooth compact cutoff farther away. -/
structure Gaps (u : Traces v) where
  F : Space → ℝ
  G : Space → ℝ
  first : Squared F
  last : Squared G
  core : ∀ x, F x = ‖u.A x - u.B x‖^2
  shell : ∀ x ∈ thickening 1 (closure (outsideRegion v)),
    G x = ‖u.B x - v.v.correction.Y x‖^2

theorem gaps (u : Traces v) : Nonempty (Gaps u) := by
  have p := u.extension
  obtain ⟨Z,c,k,e⟩ := cut_regular (v.v.dom.co.cthickening (r:=1)) isOpen_univ
    (subset_univ _) (by norm_num) v.v.correction.cy.contDiffOn
  refine ⟨_,_,squared (p.a.sub p.b) (p.ka.sub p.kb),
    squared (p.b.sub c) (p.kb.sub k),fun _ => rfl,?_⟩
  intro x hx
  rw [(e x (thickening_subset_cthickening _ _ hx)).self_of_nhds]

variable {u : Traces v}

theorem Gaps.first_trace (j : Gaps u) {x : Space} (h : x ∈ frontier (inside v)) :
    j.F x = ‖v.v.F x - v.v.G x‖^2 := by
  have m := frontier_subset_closure h
  have e : x ∉ inside v := fun t => h.2 (mem_interior_iff_mem_nhds.mpr (v.v.dom.oi.mem_nhds t))
  rw [j.core,u.extension.core m,u.extension.shell ⟨subset_closure (v.v.nested m),e⟩]
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right]

theorem Gaps.last_trace (j : Gaps u) {x : Space} (h : x ∈ frontier (outsideRegion v)) :
    j.G x = ‖v.v.G x - (v.H x + v.v.correction.Y x)‖^2 := by
  have m := frontier_subset_closure h
  have e : x ∉ inside v := fun t => h.2 (mem_interior_iff_mem_nhds.mpr
    (v.v.dom.oo.mem_nhds (v.v.dom.nested t)))
  rw [j.shell x (mem_thickening_iff.mpr ⟨x,m,by simp⟩),u.extension.shell ⟨m,e⟩,
    Pi.sub_apply,sub_sub]

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
