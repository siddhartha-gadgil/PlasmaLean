/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPathEnergy

/-! # Compactly supported divergence tests for local scalar potentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

open scoped RealInnerProductSpace

theorem local_test {K U : Set Space} (cp : IsCompact K) (op : IsOpen U) (sub : K ⊆ U)
    {Y : Space → Space} (vy : VacuumField U Y) {ψ : Space → ℝ}
    (reg : ∀ x ∈ K, ContDiffAt ℝ 1 ψ x) :
    ∃ W : Space → Space, ContDiff ℝ 1 W ∧ HasCompactSupport W ∧
      ∀ x ∈ K, W x = ψ x • Y x ∧ fieldDiv W x = fderiv ℝ ψ x (Y x) := by
  let V := U ∩ interior {x | ContDiffAt ℝ 1 ψ x}
  have inc : K ⊆ V := fun x hx => ⟨sub hx,mem_interior_iff_mem_nhds.mpr
    ((reg x hx).eventually (by simp))⟩
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open (op.inter isOpen_interior) inc
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) K)
  let W := χ • (ψ • Y)
  have zero (x) (hx : x ∉ cthickening δ K) : W x = 0 := by
    have e : χ x = 0 := by
      by_contra h
      exact hx (thickening_subset_cthickening δ K (supp ▸ (show x ∈ Function.support χ from h)))
    simp [W,e]
  refine ⟨W,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ cthickening δ K
    · have sm : ContDiffAt ℝ 1 ψ x := interior_subset (hδ hx).2
      exact (show ContDiff ℝ 1 χ by simpa using smooth).contDiffAt.smul
        (sm.smul ((vy.contDiffOn.contDiffAt (op.mem_nhds (hδ hx).1)).of_le (by norm_num)))
    · apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds
        (show x ∈ (cthickening δ K)ᶜ from hx)] with y hy
      exact zero y hy
  · apply (cp.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport W)
    exact closure_minimal (fun x hx => by_contra fun n => hx (zero x n)) isClosed_cthickening
  intro x hx
  have eq : W =ᶠ[𝓝 x] fun y => ψ y • Y y := by
    have m : x ∈ thickening (δ/2) K := mem_thickening_iff.mpr ⟨x,hx,by simpa using half_pos pδ⟩
    filter_upwards [isOpen_thickening.mem_nhds m] with y hy
    simp [W,(one y).mp (thickening_subset_cthickening _ _ hy)]
  refine ⟨eq.eq_of_nhds,?_⟩
  have div := QSRank.fieldDiv_smul ((reg x hx).differentiableAt one_ne_zero)
    (vy.analyticOnNhd _ (sub hx)).differentiableAt
  rw [vy.div_eq_zero x (sub hx),mul_zero,add_zero] at div
  rw [fieldDiv,eq.fderiv_eq]
  exact div

end Persist

end PlasmaLean.Circular.Construction.Flow
