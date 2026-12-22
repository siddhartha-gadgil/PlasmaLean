/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpJointWindow
public import PlasmaLean.Design.CircularJumpAvoid
public import PlasmaLean.Design.CircularJumpGap

/-! # Positive angle for small pressure jumps on either side of the seed winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric

theorem signed_angle_window {R z : ℝ → ℝ → ℝ} {B : Map3} {ω β γ : ℝ} (pg : 0 < γ)
    (freq : ω ∈ CoilControl.retained γ 3)
    (emb : EmbeddedTorus R z) (seed : MarkedSeed (torusMap R z) B ω β)
    (ξ s : ℝ) (px : 0 < ξ) (ns : s ≠ 0) :
    ∃ (x r δ : ℝ) (b : ℂ → ℂ), Irrational x ∧
      (∃ γ : ℝ, 0 < γ ∧ x ∈ CoilControl.retained γ 3) ∧ 0 < s*(x-ω) ∧ 0 < r ∧ 0 < δ ∧
      DifferentiableOn ℂ b (ball 0 δ) ∧ ∀ t : ℝ, 0 ≤ t → t < δ →
        |(b t).re-β| < ξ ∧ ∃ tr : WindingTrace (torusMap R z) B t x r (b t).re,
          tr.HasCollar ∧ ∃ c : ℝ, 0 < c ∧ ∀ q, ∀ l : ℝ, c ≤ ‖tr.X q - l • B q‖ := by
  obtain ⟨η,pη,lη,pick⟩ := CoilControl.retained_three_sides pg freq
  obtain ⟨data⟩ := AffineSurface.of_marked seed
  obtain ⟨r,pr,C,δ,e,pc,pd,pe,get⟩ := AffineSurface.joint_window data pη lη
  obtain ⟨a,pa,la⟩ := exists_between (lt_min one_pos (div_pos px pc))
  obtain ⟨la,small⟩ := lt_min_iff.mp la
  let h := min 1 (a*e/2)
  have ph : 0 < h := by unfold h; positivity
  have choose : ∃ x ∈ CoilControl.retained η 3, |x-ω| < h ∧ 0 < s*(x-ω) := by
    rcases lt_or_gt_of_ne ns with neg|pos
    · obtain ⟨x,hx,m⟩ := (pick h ph).2
      exact ⟨x,m,abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,
        mul_pos_of_neg_of_neg neg (sub_neg.mpr hx.2)⟩
    · obtain ⟨x,hx,m⟩ := (pick h ph).1
      exact ⟨x,m,abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,
        mul_pos pos (sub_pos.mpr hx.1)⟩
  obtain ⟨x,m,near,side⟩ := choose
  obtain ⟨u,v⟩ := lt_min_iff.mp near
  have mem : x ∈ CoilControl.patch ω (2*η) 1 := by
    unfold CoilControl.patch
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact ⟨m,by linarith [(abs_lt.mp u).1],by linarith [(abs_lt.mp u).2]⟩
  obtain ⟨b,ab,bd,X,ct,go⟩ := get a pa la.le x mem v.le
  have ad := mul_pos pa pd
  obtain ⟨G,wind,af,aa,dx,xa,ax⟩ := go 0 le_rfl ad
  obtain ⟨tr,_,eA⟩ := AffineSurface.realizeWithLabels seed wind af aa
  have ne : x ≠ ω := by rintro rfl; simp at side
  obtain ⟨d,pd',ok⟩ := Metric.eventually_nhds_iff.mp (avoid_direction seed tr pr ne dx
    (by rw [eA]; exact xa) (by rw [eA]; exact ax) ct)
  refine ⟨x,r,min (a*δ) d,b,CoilControl.retained_irrational pη m,⟨η,pη,m⟩,side,pr,lt_min ad pd',
    ab.mono (ball_subset_ball (min_le_left _ _)),?_⟩
  intro t pt lt
  obtain ⟨ht,td⟩ := lt_min_iff.mp lt
  obtain ⟨Y,wy,fy,ay,dy,ya,by'⟩ := go t pt ht
  obtain ⟨tr',_,eY⟩ := AffineSurface.realizeWithLabels seed wy fy ay
  refine ⟨?_,tr',tr'.collar seed.ak emb,jump_gap seed tr' (ok (by
    simpa [Real.dist_eq,abs_of_nonneg pt] using td) tr' dy (by rw [eY]; exact ya)
    (by rw [eY]; exact by'))⟩
  have inb : (t:ℂ) ∈ ball (0:ℂ) (a*δ) := by
    simpa [Metric.mem_ball,Real.norm_eq_abs,abs_of_nonneg pt] using ht
  simpa using (Complex.abs_re_le_norm (b t - β)).trans_lt
    ((bd t inb).trans_lt ((lt_div_iff₀ pc).mp small))

end Persist

end PlasmaLean.Circular.Construction.Flow
