/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTiltGraph

/-! # Changing from Newton labels to straightened Hamilton–Jacobi graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real

/-- The two vanishing residuals in forward label coordinates. -/
structure LabelGraph (H V : ℝ × ℝ → ℝ → ℝ) (ω b : ℝ) where
  X : ℝ × ℝ → ℝ
  W : ℝ × ℝ → ℝ
  c : ℝ
  cx : ContDiff ℝ 1 X
  cw : ContDiff ℝ 1 W
  xa : ∀ x y, X (x+2*π,y) = X (x,y)+2*π
  xu : ∀ x y, X (x,y+2*π) = X (x,y)
  wa : ∀ x y, W (x+2*π,y) = W (x,y)+2*π*b
  wu : ∀ x y, W (x,y+2*π) = W (x,y)+2*π*c
  small : ∀ z, ‖fderiv ℝ X z - ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1/2
  E : ∀ z, fderiv ℝ W z (0,1) -
    (fderiv ℝ W z (1,0) / fderiv ℝ X z (1,0)) * fderiv ℝ X z (0,1) +
    H (X z,z.2) (fderiv ℝ W z (1,0) / fderiv ℝ X z (1,0)) = 0
  R : ∀ z, V (X z,z.2) (fderiv ℝ W z (1,0) / fderiv ℝ X z (1,0)) -
    (fderiv ℝ X z (0,1) + ω * fderiv ℝ X z (1,0)) = 0

namespace LabelGraph
variable {H V : ℝ × ℝ → ℝ → ℝ} {ω b : ℝ} (g : LabelGraph H V ω b)

def P (z : ℝ × ℝ) := fderiv ℝ g.W z (1,0) / fderiv ℝ g.X z (1,0)

theorem bounds (z : ℝ × ℝ) : fderiv ℝ g.X z (1,0) ∈ Icc (1/2) (3/2) := by
  have h := ContinuousLinearMap.le_of_opNorm_le _ (g.small z) (1,0)
  simp [Prod.norm_def, Real.norm_eq_abs, abs_le] at h
  constructor <;> linarith

variable (A : ℝ × ℝ → ℝ) (ca : ContDiff ℝ 1 A)
    (xa : ∀ z : ℝ × ℝ, g.X (A z,z.2) = z.1)
    (ax : ∀ z : ℝ × ℝ, A (g.X z,z.2) = z.1)

include ca in
theorem chain {f : ℝ × ℝ → ℝ} (cf : ContDiff ℝ 1 f) (z d : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => f (A p,p.2)) z d =
      fderiv ℝ f (A z,z.2) (1,0) * fderiv ℝ A z d + fderiv ℝ f (A z,z.2) (0,1) * d.2 := by
  have ha := ((ca.differentiable (by norm_num) z).hasFDerivAt.prodMk hasFDerivAt_snd)
  have hf := (cf.differentiable (by norm_num) (A z,z.2)).hasFDerivAt
  have he := (hf.comp z ha).fderiv
  change fderiv ℝ (f ∘ fun p : ℝ × ℝ => (A p,p.2)) z d = _
  rw [he]
  change fderiv ℝ f (A z,z.2) (fderiv ℝ A z d,d.2) = _
  have split : (fderiv ℝ A z d,d.2) =
      fderiv ℝ A z d • ((1,0) : ℝ × ℝ) + d.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

include ca xa in
theorem inverse (z d : ℝ × ℝ) :
    fderiv ℝ g.X (A z,z.2) (1,0) * fderiv ℝ A z d +
    fderiv ℝ g.X (A z,z.2) (0,1) * d.2 = d.1 := by
  rw [← chain A ca g.cx, show (fun p : ℝ × ℝ => g.X (A p,p.2)) = Prod.fst from funext xa,
    hasFDerivAt_fst.fderiv]
  rfl

include ca xa in
theorem jac (z : ℝ × ℝ) :
    fderiv ℝ A z (1,0) = 1 / fderiv ℝ g.X (A z,z.2) (1,0) := by
  have pos : 0 < fderiv ℝ g.X (A z,z.2) (1,0) := lt_of_lt_of_le (by norm_num) (g.bounds _).1
  rw [eq_div_iff pos.ne', mul_comm]
  simpa using g.inverse A ca xa z (1,0)

include ca xa in
theorem momentum (z : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => g.W (A p,p.2)) z (1,0) = g.P (A z,z.2) := by
  rw [chain A ca g.cw, g.jac A ca xa]
  simp [P, div_eq_mul_inv]

/-- Pull the generating function back by a two-sided angular inverse. -/
def graph : TiltGraph H V (1/2) 2 ω b := by
  have pa (x y : ℝ) : A (x+2*π,y) = A (x,y)+2*π := by
    have h := ax (A (x,y)+2*π,y)
    dsimp only at h
    rw [g.xa, xa (x,y)] at h
    exact h
  have pu (x y : ℝ) : A (x,y+2*π) = A (x,y) := by
    have h := ax (A (x,y),y+2*π)
    dsimp only at h
    rw [g.xu, xa (x,y)] at h
    exact h
  refine {
    F := fun z => g.W (A z,z.2)
    A := A
    c := g.c
    cf := g.cw.comp (ca.prodMk contDiff_snd)
    ca := ca
    fa := fun x y => by dsimp only; rw [pa, g.wa]
    fu := fun x y => by dsimp only; rw [pu, g.wu]
    pa := pa
    pu := pu
    bound := ?_
    hj := ?_
    flow := ?_ }
  · intro z
    rw [g.jac A ca xa]
    obtain ⟨lo, hi⟩ := g.bounds (A z,z.2)
    have pos : 0 < fderiv ℝ g.X (A z,z.2) (1,0) := by linarith
    exact ⟨(le_div_iff₀ pos).mpr (by linarith), (div_le_iff₀ pos).mpr (by linarith)⟩
  · intro z
    rw [g.momentum A ca xa, chain A ca g.cw]
    have h := g.E (A z,z.2)
    rw [xa z] at h
    have du := g.inverse A ca xa z (0,1)
    simp only [mul_one] at du ⊢
    have pos : 0 < fderiv ℝ g.X (A z,z.2) (1,0) := lt_of_lt_of_le (by norm_num) (g.bounds _).1
    have hp : g.P (A z,z.2) * fderiv ℝ g.X (A z,z.2) (1,0) =
        fderiv ℝ g.W (A z,z.2) (1,0) := div_mul_cancel₀ _ pos.ne'
    change fderiv ℝ g.W (A z,z.2) (0,1) - g.P (A z,z.2) * fderiv ℝ g.X (A z,z.2) (0,1)
      + H z (g.P (A z,z.2)) = 0 at h
    rw [← hp]
    linear_combination h + g.P (A z,z.2) * du
  · intro z
    rw [g.momentum A ca xa]
    have h := g.R (A z,z.2)
    rw [xa z] at h
    change V z (g.P (A z,z.2)) - (fderiv ℝ g.X (A z,z.2) (0,1) +
      ω * fderiv ℝ g.X (A z,z.2) (1,0)) = 0 at h
    have du := g.inverse A ca xa z (0,1)
    have da := g.inverse A ca xa z (1,0)
    simp only [mul_one, mul_zero, add_zero] at da du
    linear_combination fderiv ℝ A z (1,0) * h + fderiv ℝ A z (1,0) * du +
      (ω - fderiv ℝ A z (0,1)) * da

theorem graph_mom (z : ℝ × ℝ) :
    (g.graph A ca xa ax).mom z = g.P (A z,z.2) := g.momentum A ca xa z

end LabelGraph
end PlasmaLean.Circular.CoilControl.Newton
