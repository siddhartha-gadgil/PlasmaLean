/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialPole
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialLoaded

/-! # Compact support of the change and separation from the actual volume winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

/-- Field increment produced by smoothing the plasma current. -/
def change (v : Device τ β) (r : ℝ) : Space → Space :=
  smoothField r (selfField v) - selfField v

theorem change_zero (p : 0 < r) {x : Space} (m : x ∉ cthickening r (outsideRegion v)) :
    change v r x = 0 := by
  have z : x ∉ thickening r (faces v) :=
    fun j => m (cover v r (thickening_subset_cthickening _ _ j))
  exact sub_eq_zero.mpr (unchanged p z)

theorem change_int (v : Device τ β) (p : 0 < r) : Integrable (change v r) := by
  have k : IsCompact (cthickening r (outsideRegion v)) := by
    rw [← cthickening_closure]
    exact v.v.dom.co.cthickening
  have l : MemLp (change v r) 2 volume := (mixing v p).1.sub (self_mem v)
  refine ((l.locallyIntegrable (by norm_num)).integrableOn_isCompact k
    ).integrable_of_forall_notMem_eq_zero (fun _ j => change_zero p j)

/-- Uniform separation from every nonzero source in an actual winding
representation. The size of the gap is allowed to depend on the device. -/
theorem winding_sources (m : cthickening r (outsideRegion v) ⊆ v.W) :
    ∃ I : Space → Space, Integrable I ∧ v.H = volumeField pulsePermeability I ∧
      ∃ d > (0:ℝ), ∀ x ∈ cthickening r (outsideRegion v), ∀ y : Space, I y ≠ 0 → d ≤ ‖x-y‖ := by
  have sep {C : Set Space} {I : Space → Space} (cp : IsCompact C)
      (sub : (fun y => (1:ℝ) • y) '' v.K ⊆ Cᶜ)
      (off : ∀ y ∉ C, I y = 0) :
      ∃ d > (0:ℝ), ∀ x ∈ cthickening r (outsideRegion v), ∀ y : Space, I y ≠ 0 → d ≤ ‖x-y‖ := by
    have k : IsCompact (cthickening r (outsideRegion v)) := by
      rw [← cthickening_closure]
      exact v.v.dom.co.cthickening
    have h : cthickening r (outsideRegion v) ⊆ Cᶜ := fun x hx =>
      sub ⟨x,interior_subset (v.wall.wall.inside (subset_closure (m hx))),one_smul _ _⟩
    obtain ⟨d,p,g⟩ := k.exists_cthickening_subset_open cp.isClosed.isOpen_compl h
    refine ⟨d,p,fun x hx y hy => ?_⟩
    by_contra! a
    exact hy (off y (g (mem_cthickening_of_dist_le y x d _ hx
      (by rw [dist_comm,dist_eq_norm]; exact a.le))))
  obtain ⟨_,_,_,_,_,_,_,b,_,_,cp,sub,off,_,eq,_⟩ := v.family 1 zero_lt_one
  refine ⟨_,b.integrable,?_,sep cp sub off⟩
  rw [v.winding]
  funext y
  simpa only [inv_one,one_smul] using (eq y).symm

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
