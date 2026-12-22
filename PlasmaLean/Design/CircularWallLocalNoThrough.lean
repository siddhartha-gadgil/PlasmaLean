/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMovingIntegrable

/-! # Localization of weak no-through-flow tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

theorem local_noThrough {D : Set Space} {Y : Space → Space} (cp : IsCompact (closure D))
    (md : MeasurableSet D)
    (weak : ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x in D, fderiv ℝ ψ x (Y x)) = 0) : NoThrough D (closure D) Y := by
  intro ψ reg
  let V := interior {x | ContDiffAt ℝ 1 ψ x}
  have inc : closure D ⊆ V := fun x hx => mem_interior_iff_mem_nhds.mpr
    ((reg x hx).eventually (by simp))
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open isOpen_interior inc
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) (closure D))
  let W := χ * ψ
  have zero (x) (hx : x ∉ cthickening δ (closure D)) : W x = 0 := by
    have e : χ x = 0 := by
      by_contra h
      exact hx (thickening_subset_cthickening δ _ (supp ▸ (show x ∈ Function.support χ from h)))
    simp [W,e]
  have cw : ContDiff ℝ 1 W := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ cthickening δ (closure D)
    · have sm : ContDiffAt ℝ 1 ψ x := interior_subset (hδ hx)
      exact (show ContDiff ℝ 1 χ by simpa using smooth).contDiffAt.mul sm
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds
        (show x ∈ (cthickening δ (closure D))ᶜ from hx)] with y hy
      exact zero y hy
  have kw : HasCompactSupport W := by
    apply (cp.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport W)
    exact closure_minimal (fun x hx => by_contra fun n => hx (zero x n)) isClosed_cthickening
  refine Eq.trans ?_ (weak W cw kw)
  apply setIntegral_congr_fun md
  intro x hx
  have eq : W =ᶠ[𝓝 x] ψ := by
    have m := self_subset_thickening (half_pos pδ) (closure D) (subset_closure hx)
    filter_upwards [isOpen_thickening.mem_nhds m] with y hy
    simp [W,(one y).mp (thickening_subset_cthickening _ _ hy)]
  exact DFunLike.congr_fun eq.fderiv_eq.symm (Y x)

end Persist

end PlasmaLean.Circular.Construction.Flow
