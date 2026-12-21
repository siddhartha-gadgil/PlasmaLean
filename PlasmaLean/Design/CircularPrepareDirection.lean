/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareJet



/-! # Differentiating along the first angle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

theorem angular_chain {F : Angles → Angles → ℂ} {g : Angles → Angles} {z : Angles}
    (ind : ∀ a : ℂ, F (a,z.2) = F z) (dg : DifferentiableAt ℂ g z)
    (df : DifferentiableAt ℂ (F z) (g z))
    (comp : DifferentiableAt ℂ (fun w => F w (g w)) z) :
    fderiv ℂ (fun w => F w (g w)) z (1,0) =
      fderiv ℂ (F z) (g z) (fderiv ℂ g z (1,0)) := by
  have line : HasDerivAt (fun a : ℂ => (a,z.2)) (1,0) z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have left := comp.hasFDerivAt.comp_hasDerivAt z.1 line
  have right := df.hasFDerivAt.comp_hasDerivAt z.1 (dg.hasFDerivAt.comp_hasDerivAt z.1 line)
  simp only [Function.comp_def,ind] at left right
  exact left.unique right

theorem gradient_eq (L : Angles →L[ℂ] ℂ) :
    L = JetData.gradient (L (1,0)) (L (0,1)) := by
  apply ContinuousLinearMap.ext
  intro x
  change L x = L (1,0) * x.1 + L (0,1) * x.2
  rw [mul_comm, mul_comm _ x.2, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

end PlasmaLean.Circular.CoilControl.Newton
