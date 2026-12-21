/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledGradient
public import PlasmaLean.Design.CircularUniformDeviation

/-! # Normalized winding traces as uniform analytic surface gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Set Metric Fields PlasmaLean.Circular.Construction PlasmaLean.Circular.Construction.Flow
open scoped RealInnerProductSpace

variable {ι : Type*} {K : Map3} {B : Space → Space} {ω : ℝ} {t x r b : ι → ℝ}

theorem uniform_trace_gradient (seed : ImmersedSeed K (B ∘ K) ω)
    (a : ∀ i, WindingTrace K (B ∘ K) (t i) (x i) (r i) (b i)) (s : ι → ℝ)
    {W : ι → Angular}
    (bound : ∀ y, ∃ d M : ℝ, 0 < d ∧ (∀ i, AnalyticOnNhd ℂ (W i) (ball (embedPoint y) d)) ∧
      (∀ i, ∀ z ∈ ball (embedPoint y) d, ‖W i z‖ ≤ M))
    (sl : ∀ i, slice (W i) = (s i)⁻¹ • ((a i).F - seed.F)) (y : Plane) :
    Cauchy.UniformData (Cauchy.deviation K B (fun i => (a i).X) s) y := by
  let D := Cauchy.deviation K B (fun i => (a i).X) s
  let F := fun i => (s i)⁻¹ • ((a i).F - seed.F)
  have eq : D = fun i => surfaceGrad K (F i) := by
    funext i z
    obtain ⟨v,w,_,vel,_⟩ := (a i).flow z
    obtain ⟨u,hu⟩ := (surfaceGrad_spec (F := seed.F) (seed.imm z)).1
    rw [seed.gradient] at hu
    obtain ⟨⟨q,hq⟩,dual⟩ := surfaceGrad_spec (F := F i) (seed.imm z)
    have tang : fderiv ℝ K z ((s i)⁻¹ • ((v,w)-u) - q) = D i z - surfaceGrad K (F i) z := by
      rw [map_sub,map_smul,map_sub,vel,hu,hq]
      rfl
    have pairing (p : Plane) : ⟪D i z - surfaceGrad K (F i) z, fderiv ℝ K z p⟫ = 0 := by
      rw [inner_sub_left,dual]
      have f := ((a i).af z trivial).differentiableAt
      have g := (seed.af z trivial).differentiableAt
      unfold F
      rw [fderiv_const_smul (f.sub g),fderiv_sub f g]
      simp only [D,Cauchy.deviation,Pi.smul_apply,Pi.sub_apply,real_inner_smul_left,inner_sub_left,
        (a i).dual,seed.pot,smul_apply,sub_apply,smul_eq_mul,sub_self]
    have z0 := pairing ((s i)⁻¹ • ((v,w)-u) - q)
    rw [tang,inner_self_eq_zero,sub_eq_zero] at z0
    exact z0
  change Cauchy.UniformData D y
  rw [eq]
  exact uniform_gradient seed.ak seed.imm bound sl y

end PlasmaLean.Circular.CoilControl.Newton
