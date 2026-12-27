/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollisionBoost

/-! # Two-body energies and sharp center-frame bounds for the helium nucleus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields
open scoped RealInnerProductSpace

namespace Collision

/-- Helium total energy in the incoming center frame. -/
def h (W : ℝ) : ℝ := (W^2+A^2-N^2)/(2*W)

/-- Magnitude of either product three-momentum in that frame. -/
def kstar (W : ℝ) : ℝ := Real.sqrt (h W ^ 2-A^2)

/-- Energy fraction expressed as a function of the squared invariant. -/
def share (q : ℝ) : ℝ := 1/2 + (A^2-N^2)/(2*q)

/-- The helium share of the invariant energy. -/
theorem h_share {W : ℝ} (p : 0 < W) : h W/W = share (W^2) := by
  unfold h share
  field_simp
  ring

/-- The change of center energy relative to threshold has an exact secant formula. -/
theorem h_change {W : ℝ} (p : 0 < W) :
    h W - h M = (W-M)*(1-share (W*M)) := by
  have q := M_pos
  unfold h share
  field_simp
  ring

/-- Derivative of the alpha total energy as the invariant mass varies. -/
theorem h_deriv {W : ℝ} (p : 0 < W) : HasDerivAt h (1-h W/W) W := by
  have u := (((hasDerivAt_id' W).pow 2).add_const (A^2)).sub_const (N^2)
  have v := (hasDerivAt_id' W).const_mul 2
  convert u.div v (by dsimp; positivity) using 1
  · rfl
  norm_num [h]
  field_simp

/-- Exact central values give both the threshold energy and uniform endpoint
inequalities for the product mass difference. -/
theorem center_constants : h M-A ∈ Ioo 3560.85 3560.86 ∧
    A^2-N^2 ∈ Ioo (0.5928*(M+82)^2) (0.593*M^2) := by
  norm_num [h,M,D,T,A,N,restEnergy,Bosch.D,Bosch.Tm,Bosch.A,Bosch.N]

/-- One pair of rational endpoint estimates bounds both shares and secants. -/
theorem share_bounds {x y : ℝ} (hx : x ∈ Icc M (M+82)) (hy : y ∈ Icc M (M+82)) :
    share (x*y) ∈ Ioo 0.7964 0.7965 := by
  have p := M_pos.trans_le hx.1
  have q := M_pos.trans_le hy.1
  have a := mul_le_mul hx.1 hy.1 M_pos.le p.le
  have b := mul_le_mul hx.2 hy.2 q.le (by linarith only [M_pos])
  unfold share
  constructor
  · rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity)]
    linarith only [center_constants.2.1,b]
  · rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
    linarith only [center_constants.2.2,a]

namespace Incident

variable (i : Incident)

/-- Accepted laboratory events stay in the small invariant-mass interval. -/
theorem W_active (a : i.Accepted) : i.W ∈ Icc M (M+82) := by
  have p := a.2
  unfold E at p
  exact ⟨i.W_lower,by linarith only [p]⟩

/-- The fraction carried by helium is uniformly separated from zero and one. -/
theorem alpha_share (a : i.Accepted) : h i.W/i.W ∈ Ioo 0.7964 0.7965 := by
  rw [h_share i.W_pos,pow_two]
  exact share_bounds (i.W_active a) (i.W_active a)

/-- Center-frame kinetic energy as a narrow affine enclosure in the true energy. -/
theorem alpha_affine (a : i.Accepted) :
    h i.W-A ∈ Ioo (3560.85+0.2035*i.E) (3560.86+0.2036*i.E) := by
  have b := share_bounds (i.W_active a) (show M ∈ Icc M (M+82) from
    ⟨le_rfl,le_add_of_nonneg_right (by norm_num)⟩)
  have d := h_change i.W_pos
  have p : 0 ≤ i.W-M := i.center.1
  unfold E
  constructor <;> linarith only [center_constants.1.1,center_constants.1.2,d,
    mul_le_mul_of_nonneg_left b.1.le p,mul_le_mul_of_nonneg_left b.2.le p]

/-- The accepted events give a positive center kinetic energy below 3578 keV. -/
theorem center_window (a : i.Accepted) : h i.W-A ∈ Ioo 3560 3578 := by
  obtain ⟨l,u⟩ := i.alpha_affine a
  constructor <;> linarith only [l,u,a.1,a.2]

/-- Lab directions may be arbitrary. The center momentum magnitude is bounded
independently of both the accepted incident pair and the emission direction. -/
theorem center_momentum (a : i.Accepted) : kstar i.W ∈ Ioo 0 164000 := by
  obtain ⟨l,u⟩ := i.center_window a
  have p := positive.2.2.1
  have q : 0 < h i.W-A := by linarith only [l]
  have s : 0 < h i.W+A := by linarith only [q,p]
  refine ⟨Real.sqrt_pos.mpr (by linarith only [mul_pos q s]),?_⟩
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 164000)).mpr
  have v : h i.W+A < 2*3727380+3578 := by linarith only [u,masses.2.2.2.1.2]
  linarith only [mul_le_mul u.le v.le s.le (by norm_num : (0:ℝ) ≤ 3578)]

/-- Both center energies are on the positive mass shells at the same momentum magnitude. -/
theorem center_shells (a : i.Accepted) :
    0 < h i.W ∧ 0 < i.W-h i.W ∧
    h i.W ^ 2 = A^2+kstar i.W ^ 2 ∧ (i.W-h i.W)^2 = N^2+kstar i.W ^ 2 := by
  have p := positive.2.2.1
  have q : A < h i.W := by linarith only [(i.center_window a).1]
  have l := (div_lt_iff₀ i.W_pos).mp (i.alpha_share a).2
  have z := pow_le_pow_left₀ p.le q.le 2
  have e : h i.W*(2*i.W) = i.W^2+A^2-N^2 :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) i.W_pos).ne'
  rw [kstar,Real.sq_sqrt (sub_nonneg.mpr z)]
  exact ⟨p.trans q,by linarith only [l,i.W_pos],by ring,by linarith only [e]⟩

end Incident

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
