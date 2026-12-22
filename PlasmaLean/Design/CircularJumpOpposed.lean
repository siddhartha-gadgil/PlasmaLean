/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpSign
public import PlasmaLean.Design.CircularJumpAngle
public import PlasmaLean.Design.CircularJumpSignedWindow

/-! # An outer current of opposite sign for small second pressure drops -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open Stress PhaseData

theorem opposed_drop {R z S w : ℝ → ℝ → ℝ} {V : Set Space} {F G : Space → Space}
    {μ P Q L x β γ : ℝ}
    (reg : ∀ U, range (torusMap S w) ⊆ U → StackDomains R z S w domain V U)
    (vf : VacuumField domain F) (vg : VacuumField V (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • G) (torusMap R z y))
    (tgo : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = (L • G) (torusMap S w y))
    (pm : 0 < μ) (pl : 0 < L)
    (ji : ∀ y, ‖(L • G) (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(P-Q))
    (pg : 0 < γ) (freq : x ∈ CoilControl.retained γ 3)
    (seed : MarkedSeed (torusMap S w) (G ∘ torusMap S w) x β) (nz : β ≠ 0) :
    ∀ ξ : ℝ, 0 < ξ → ∃ y Δ : ℝ, Irrational y ∧ y ≠ x ∧ 0 < Δ ∧
      ∀ H : ℝ, H ≤ Q → Q-H < Δ →
      ∃ b : ℝ, |b-β| < ξ ∧ β*(b-β) < 0 ∧ 0 < β*b ∧
        ExactStack R z S w V F G L μ P Q H y b := by
  intro ξ px
  have emb := (reg univ (subset_univ _)).outer
  obtain ⟨y,r,δ,b,iy,side,pr,pd,ab,get⟩ :=
    signed_window pg freq (fun _ => jump_window emb seed) (min ξ |β|) (-β)
      (lt_min px (abs_pos.mpr nz)) (neg_ne_zero.mpr nz)
  have ne : y ≠ x := by rintro rfl; simp at side
  obtain ⟨_,tr,_⟩ := get 0 le_rfl pd
  have sign := jump_sign seed tr pr ne
  have neg : β*((b (0:ℝ)).re-β) < 0 := by
    have pos := mul_pos side sign
    by_contra! h
    nlinarith [mul_nonneg h (sq_nonneg (y-x))]
  have cont : ContinuousAt (fun t : ℝ => β*((b t).re-β)) 0 := by
    have h := ab.differentiableAt (ball_mem_nhds (0:ℂ) pd)
    have d : ContinuousAt (fun t : ℝ => b t) 0 :=
      (show ContinuousAt b ((0:ℝ):ℂ) by simpa using h.continuousAt).comp
        Complex.continuous_ofReal.continuousAt
    exact continuousAt_const.mul ((Complex.continuous_re.continuousAt.comp d).sub continuousAt_const)
  obtain ⟨ε,pe,sm⟩ := Metric.eventually_nhds_iff.mp (cont.eventually (gt_mem_nhds neg))
  refine ⟨y,min δ ε*L^2/μ,iy,ne,by positivity,?_⟩
  intro H hq small
  let t := μ*(Q-H)/L^2
  have pt : 0 ≤ t := div_nonneg (mul_nonneg pm.le (sub_nonneg.mpr hq)) (sq_nonneg _)
  have lt : t < min δ ε := (div_lt_iff₀ (by positivity : 0 < L^2)).mpr
    (by linarith [(lt_div_iff₀ pm).mp small])
  obtain ⟨bd,a,col⟩ := get t pt (lt_min_iff.mp lt).1
  refine ⟨(b t).re,(lt_min_iff.mp bd).1,sm (by simpa [Real.dist_eq,abs_of_nonneg pt]
    using (lt_min_iff.mp lt).2),?_,exact_stack reg vf vg tf tgi tgo pm ji a pr
    (by unfold t; field_simp) col⟩
  have w := abs_lt.mp (lt_min_iff.mp bd).2
  rcases lt_or_gt_of_ne nz with n|p
  · rw [abs_of_neg n] at w
    exact mul_pos_of_neg_of_neg n (by linarith)
  · rw [abs_of_pos p] at w
    exact mul_pos p (by linarith)

end Persist

end PlasmaLean.Circular.Construction.Flow
