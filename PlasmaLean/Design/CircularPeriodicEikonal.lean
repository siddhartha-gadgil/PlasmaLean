/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDominatedEnvelope
public import PlasmaLean.Design.CircularDominatedRegular
public import PlasmaLean.Design.CircularStrictTent
public import PlasmaLean.Design.CircularDominatedBump
public import Mathlib.Analysis.Calculus.Rademacher

/-! # Saturation almost everywhere for periodic eikonal data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F H : ℝ × ℝ → ℝ}
variable {S : Set (ℝ × ℝ)}


def angleGrid : Set (ℝ × ℝ) := {q | cos q.1 = 1 ∧ cos q.2 = 1}

theorem grid_closed : IsClosed angleGrid :=
  (isClosed_eq (Real.continuous_cos.comp continuous_fst) continuous_const).inter
    (isClosed_eq (Real.continuous_cos.comp continuous_snd) continuous_const)

theorem grid_countable : angleGrid.Countable := by
  apply (countable_range (fun p : ℤ × ℤ => (p.1 * (2*π),p.2 * (2*π)))).mono
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨n,hn⟩ := (cos_eq_one_iff x).mp hx
  obtain ⟨k,hk⟩ := (cos_eq_one_iff y).mp hy
  exact ⟨(n,k),Prod.ext hn hk⟩

theorem bounded_metric (ca : Continuous A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t)) :
    ∃ M : ℝ, ∀ q, ‖A q‖ ≤ M := by
  obtain ⟨M,b⟩ := ((isCompact_Icc (a := 0) (b := 2*π)).prod
    (isCompact_Icc (a := 0) (b := 2*π))).exists_bound_of_continuousOn ca.continuousOn
  refine ⟨M,?_⟩
  rintro ⟨x,t⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn hk
  have ex : Function.Periodic (fun x => A (x,t-k • (2*π))) (2*π) := fun _ => px _ _
  have et : Function.Periodic (fun t => A (x,t)) (2*π) := pt x
  have eq : A (x-n • (2*π),t-k • (2*π)) = A (x,t) :=
    (ex.sub_zsmul_eq (x := x) n).trans (et.sub_zsmul_eq (x := t) k)
  rw [← eq]
  exact b _ ⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hk⟩

theorem GreatestBelow.saturates (h : GreatestBelow A S H F) (ca : Continuous A)
    (cl : IsClosed S) {q : ℝ × ℝ} (off : q ∉ S) (df : DifferentiableAt ℝ F q) :
    ∃ v, v ≠ 0 ∧ ‖A q v‖ ≤ fderiv ℝ F q v := by
  classical
  by_contra! strict
  obtain ⟨ε,ep,ball⟩ := Metric.isOpen_iff.mp cl.isOpen_compl q off
  obtain ⟨r,G,rp,lt,up,edge,localG⟩ := strict_tent ca df strict ep
  have improved := h.1.bump rp edge localG
  have le := h.2.2 _ improved (fun x hx => by
    have outside : x ∉ Metric.closedBall q r := fun b =>
      ball (Metric.closedBall_subset_ball lt b) hx
    rw [ite_eq_right outside]
    exact h.2.1 x hx) q
  rw [ite_eq_left (Metric.mem_closedBall_self rp.le)] at le
  exact up.not_ge (le_max_right _ _ |>.trans le)

theorem periodic_eikonal (ca : Continuous A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    {m : ℝ} (h : Dominated A H) (hx : ∀ x t, H (x+2*π,t) = H (x,t))
    (ht : ∀ x t, H (x,t+2*π) = H (x,t)+m) :
    ∃ (F : ℝ × ℝ → ℝ) (C : NNReal), LipschitzWith C F ∧ Dominated A F ∧
      (∀ x t, F (x+2*π,t) = F (x,t)) ∧ (∀ x t, F (x,t+2*π) = F (x,t)+m) ∧
      ∀ᵐ q ∂volume.prod volume, DifferentiableAt ℝ F q ∧ ∃ v, v ≠ 0 ∧ ‖A q v‖ ≤ fderiv ℝ F q v := by
  obtain ⟨M,b⟩ := bounded_metric ca px pt
  obtain ⟨F,env⟩ := h.greatest (S := angleGrid) ⟨(0,0),cos_zero,cos_zero⟩ b
  have lip := env.1.lipschitz b
  refine ⟨F,_,lip,env.1,?_,?_,?_⟩
  · have eq := env.shift (2*π,0) 0 (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,px])
      (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,angleGrid])
      (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,hx])
    exact fun x t => by simpa [Prod.mk_add_mk] using eq (x,t)
  · have eq := env.shift (0,2*π) m (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,pt])
      (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,angleGrid])
      (by rintro ⟨x,t⟩; simp [Prod.mk_add_mk,ht])
    exact fun x t => by simpa [Prod.mk_add_mk] using eq (x,t)
  · have off : ∀ᵐ q ∂volume.prod volume, q ∉ angleGrid := by
      rw [ae_iff]
      simpa using grid_countable.measure_zero (volume.prod volume : Measure (ℝ × ℝ))
    filter_upwards [lip.ae_differentiableAt,off] with q df out
    exact ⟨df,env.saturates ca grid_closed out df⟩

end PlasmaLean.Circular.Construction.Flow
