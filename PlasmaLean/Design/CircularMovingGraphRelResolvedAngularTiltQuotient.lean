/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTelescoping

/-! # The meridian differential operator on the geometric tail -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

def quotient (v z : ℝ) := (1-v*z)⁻¹

theorem quotient_deriv {v z : ℝ} (nz : v*z ≠ 1) :
    HasDerivAt (quotient v) (v * (quotient v z)^2) z := by
  have h := (((hasDerivAt_id' z).const_mul v).const_sub 1).inv (sub_ne_zero.mpr nz.symm)
  convert h using 1
  · rfl
  unfold quotient
  simp [div_eq_mul_inv,inv_pow]

def quotientTerm (v z u d e : ℝ) :=
  let q := quotient v z
  (1-z^2) * (e*q + 2*d*v*q^2 + 2*u*v^2*q^3) -
    4*z*(d*q + u*v*q^2) - 2*u*q

theorem meridian_quotient {f g : ℝ → ℝ} {v z a : ℝ} (nz : v*z ≠ 1)
    (h : ∀ x, v*x ≠ 1 → quotient v x = f x + a * (g x * quotient v x))
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (df : Differentiable ℝ (deriv f)) (dg : Differentiable ℝ (deriv g)) :
    meridian 0 (quotient v) z - meridian 0 f z =
      a * quotientTerm v z (g z) (deriv g z) (deriv (deriv g) z) := by
  have o : ∀ᶠ x in 𝓝 z, v*x ≠ 1 :=
    (continuous_const.mul continuous_id').continuousAt.eventually_ne nz
  have q : ∀ x, v*x ≠ 1 → HasDerivAt (quotient v)
      (deriv f x + a*(deriv g x * quotient v x + g x * (v*(quotient v x)^2))) x := by
    intro x hx
    have n : ∀ᶠ y in 𝓝 x, v*y ≠ 1 :=
      (continuous_const.mul continuous_id').continuousAt.eventually_ne hx
    exact ((hf x).hasDerivAt.add
      (((hg x).hasDerivAt.mul (quotient_deriv hx)).const_mul a)).congr_of_eventuallyEq
      (n.mono fun y hy => h y hy)

  have b := quotient_deriv nz
  have k := (df z).hasDerivAt.add ((((dg z).hasDerivAt.mul b).add
      ((hg z).hasDerivAt.mul ((b.pow 2).const_mul v))).const_mul a)
  have m := k.congr_of_eventuallyEq (f₁:=deriv (quotient v))
    (o.mono fun x hx => (q x hx).deriv)
  unfold meridian
  rw [m.deriv,(q z nz).deriv]
  unfold quotientTerm
  norm_num
  linear_combination -2 * h z nz

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
