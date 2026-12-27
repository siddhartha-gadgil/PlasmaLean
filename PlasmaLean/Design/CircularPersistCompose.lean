/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistDistortion

/-! # Composition of the angular conjugacies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

variable {τ s r : ℝ} {E : Plane → Plane}

theorem compose_angle (g : InvariantGraph τ s r E) (an : AnalyticOnNhd ℝ g.X univ)
    {h : ℝ → ℝ} (a : AnalyticOnNhd ℝ h univ) (deg : ∀ u, h (u+2*π) = h u + 2*π)
    (bd : ∀ u, deriv h u ∈ Icc (1/2:ℝ) 2) :
    ∃ L : ℝ ≃o ℝ, (∀ u, L u = g.H (h u)) ∧ AnalyticOnNhd ℝ (fun u => L u) univ ∧
      AnalyticOnNhd ℝ (fun u => L.symm u) univ ∧ (∀ u, L (u+2*π) = L u + 2*π) ∧
      ∀ u, deriv (fun y => L y) u ∈ Icc (1/4:ℝ) 3 := by
  have ah (u) : AnalyticAt ℝ g.H u := analyticAt_fst.comp (an u trivial)
  let l := g.H ∘ h
  have al (u) : AnalyticAt ℝ l u := (ah _).comp (a u trivial)
  have b (u) : deriv l u ∈ Icc (1/4:ℝ) 3 := by
    unfold l
    rw [deriv_comp u (ah _).differentiableAt (a u trivial).differentiableAt]
    obtain ⟨x,y⟩ := g.slope (h u)
    obtain ⟨v,w⟩ := bd u
    constructor
    · exact (by norm_num : (1/4:ℝ) ≤ 1/2 * (1/2)).trans
        (mul_le_mul x v (by norm_num) (by linarith))
    · exact (mul_le_mul y w (by linarith) (by norm_num)).trans (by norm_num)
  have m : StrictMono l := strictMono_of_deriv_pos fun u => lt_of_lt_of_le (by norm_num) (b u).1
  have dl (u) : l (u+2*π) = l u + 2*π := by simp [l,deg,g.degree]
  let L := m.orderIsoOfSurjective l (degree_one two_pi_pos (g.H.continuous.comp a.continuous) dl)
  refine ⟨L,fun _ => rfl,fun u _ => al u,?_,dl,b⟩
  intro x _
  obtain ⟨u,rfl⟩ := L.surjective x
  let d := deriv L.toHomeomorph u
  have nz : d ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (b u).1)
  let D := ContinuousLinearMap.toSpanSingleton ℝ d
  let M := ContinuousLinearMap.toSpanSingleton ℝ d⁻¹
  have left : Function.LeftInverse M D := by
    intro z
    change z * d * d⁻¹ = z
    exact mul_inv_cancel_right₀ nz z
  have right : Function.RightInverse M D := by
    intro z
    change z * d⁻¹ * d = z
    exact inv_mul_cancel_right₀ nz z
  let i := ContinuousLinearEquiv.ofContinuousLinearMap D M
    (ContinuousLinearMap.ext right) (ContinuousLinearMap.ext left)
  have eq : fderiv ℝ L.toHomeomorph u = i.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_ring
    rw [fderiv_apply_one_eq_deriv]
    exact (one_mul d).symm
  exact L.toHomeomorph.toOpenPartialHomeomorph.analyticAt_symm' (i := i) (a := u) (mem_univ _) (al u) eq

end PlasmaLean.Circular.Construction.Flow.Persist
