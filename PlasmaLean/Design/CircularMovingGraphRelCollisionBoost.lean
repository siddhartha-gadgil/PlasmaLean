/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollisionInvariant

/-! # The rotationless lab boost, its inverse and exact mass shells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields
open scoped RealInnerProductSpace

namespace Collision

/-- A future timelike total four-momentum, with explicit invariant mass. -/
structure Frame where
  P : Space
  U : ℝ
  W : ℝ
  lab_pos : 0 < U
  center_pos : 0 < W
  shell : U^2 = W^2+‖P‖^2

/-- The total incoming D–T momentum determines the boost to the lab. -/
def Incident.frame (i : Incident) : Frame :=
  ⟨i.P,i.lab,i.W,i.W_pos.trans_le i.W_upper,i.W_pos,i.W_shell⟩

namespace Frame

variable (f : Frame)

/-- Opposite spatial boost. -/
def reverse : Frame :=
  ⟨-f.P,f.U,f.W,f.lab_pos,f.center_pos,by rw [norm_neg,f.shell]⟩

/-- Longitudinal correction in the lab boost. -/
def shift (w : Space) := ⟪f.P,w⟫/(f.U+f.W)

/-- Coefficient of total momentum in the transformed three-momentum. -/
def coeff (h : ℝ) (w : Space) := (h+f.shift w)/f.W

/-- The rotationless boost of a center-frame three-momentum w with energy h. -/
def momentum (h : ℝ) (w : Space) : Space := w + f.coeff h w • f.P

/-- The corresponding lab energy. -/
def energy (h : ℝ) (w : Space) := (f.U*h+⟪f.P,w⟫)/f.W

/-- The displayed boost in terms of the linear and quadratic momentum corrections. -/
theorem momentum_eq (h : ℝ) (w : Space) :
    f.momentum h w = w + (h/f.W) • f.P + (⟪f.P,w⟫/(f.W*(f.U+f.W))) • f.P := by
  rw [momentum,add_assoc,← add_smul]
  congr 2
  simp only [coeff,shift,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Scalar identity for the longitudinal momentum. -/
theorem dot (w : Space) : ⟪f.P,w⟫ = f.shift w*(f.U+f.W) := by
  rw [shift,div_mul_cancel₀ _ (add_pos f.lab_pos f.center_pos).ne']

/-- The center energy decomposes into the boost coefficient and shift. -/
theorem center_eq (h : ℝ) (w : Space) : h = f.coeff h w*f.W-f.shift w := by
  rw [coeff,div_mul_cancel₀ _ f.center_pos.ne',add_sub_cancel_right]

/-- The lab energy uses the same two scalars. -/
theorem energy_eq (h : ℝ) (w : Space) :
    f.energy h w = f.coeff h w*f.U+f.shift w := by
  rw [energy,div_eq_iff f.center_pos.ne']
  linarith only [f.dot w,congrArg (fun x : ℝ => f.U*x) (f.center_eq h w)]

/-- Preservation of the Minkowski norm under the boost. -/
theorem invariant (h : ℝ) (w : Space) :
    f.energy h w ^ 2 - ‖f.momentum h w‖^2 = h^2-‖w‖^2 := by
  rw [f.energy_eq,momentum,norm_add_sq_real,real_inner_smul_right,real_inner_comm f.P w,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have d := congrArg (fun x : ℝ => 2*f.coeff h w*x) (f.dot w)
  have e := congrArg (fun x : ℝ => x^2) (f.center_eq h w)
  have s := congrArg (fun x : ℝ => f.coeff h w ^ 2*x) f.shell
  linarith only [d,e,s]

/-- The boost is future directed. -/
theorem energy_pos {h : ℝ} {w : Space} (hw : ‖w‖ < h) : 0 < f.energy h w := by
  have u : ‖f.P‖ < f.U := by
    apply (sq_lt_sq₀ (norm_nonneg _) f.lab_pos.le).mp
    rw [f.shell]
    exact lt_add_of_pos_left _ (sq_pos_of_pos f.center_pos)
  have q := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos u.le hw (norm_nonneg _) f.lab_pos
  apply div_pos _ f.center_pos
  linarith only [q,(abs_le.mp (abs_real_inner_le_norm f.P w)).1]

/-- Any massive product is on the positive lab mass shell. -/
theorem on_shell {m h : ℝ} {w : Space} (hm : 0 < m) (hh : 0 < h)
    (e : h^2 = m^2+‖w‖^2) : f.energy h w = H m (f.momentum h w) := by
  have l : ‖w‖ < h := by
    apply (sq_lt_sq₀ (norm_nonneg _) hh.le).mp
    rw [e]
    exact lt_add_of_pos_left _ (sq_pos_of_pos hm)
  have r : m^2+‖f.momentum h w‖^2 = f.energy h w ^ 2 := by
    linarith only [f.invariant h w,e]
  rw [H,r,Real.sqrt_sq (f.energy_pos l).le]

/-- Opposite central three-momenta and complementary energies conserve all four
components after the boost. -/
theorem conserve (h : ℝ) (w : Space) :
    f.momentum h w + f.momentum (f.W-h) (-w) = f.P ∧
    f.energy h w + f.energy (f.W-h) (-w) = f.U := by
  have c : f.coeff h w + f.coeff (f.W-h) (-w) = 1 := by
    rw [coeff,coeff,← add_div,div_eq_iff f.center_pos.ne',shift,shift,inner_neg_right]
    ring
  constructor
  · rw [momentum,momentum,add_add_add_comm,add_neg_cancel,zero_add,← add_smul,c,one_smul]
  · rw [energy,energy,← add_div,div_eq_iff f.center_pos.ne',inner_neg_right]
    ring

/-- Negating the total three-momentum reverses the lab boost exactly. -/
theorem inverse (h : ℝ) (w : Space) :
    f.reverse.momentum (f.energy h w) (f.momentum h w) = w ∧
    f.reverse.energy (f.energy h w) (f.momentum h w) = h := by
  have z : f.reverse.shift (f.momentum h w) =
      -f.shift w - f.coeff h w*(f.U-f.W) := by
    change ⟪-f.P,f.momentum h w⟫/(f.U+f.W) = _
    rw [momentum,inner_neg_left,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,div_eq_iff (add_pos f.lab_pos f.center_pos).ne']
    linarith only [f.dot w,congrArg (fun x : ℝ => f.coeff h w*x) f.shell]
  have c : f.reverse.coeff (f.energy h w) (f.momentum h w) = f.coeff h w := by
    rw [coeff,z,div_eq_iff f.reverse.center_pos.ne']
    change _ = f.coeff h w * f.W
    linarith only [f.energy_eq h w]
  constructor
  · rw [momentum,c,momentum]
    change w+f.coeff h w • f.P+f.coeff h w • (-f.P) = _
    rw [smul_neg,add_neg_cancel_right]
  · rw [f.reverse.energy_eq,c,z]
    change f.coeff h w * f.U + _ = _
    linarith only [f.center_eq h w]

end Frame

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
