/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.StrongToWeak
public import PlasmaLean.Theory.Fields.QSBallEstimate

/-!
# Normalising `B · u` to one (paper, the remark after Proposition [strong])

Let `(u, ψ, C_s)` solve the system `StrongQS` on an open set `T`, with `C_s` of class `C¹`, and
let `C_s(ψ(x₀)) ≠ 0` at some `x₀ ∈ T`. On a small ball about `x₀` replace `u` by
`u / C_s(ψ)` and `ψ` by `G(ψ)`, where `G' = 1 / C_s` near `ψ(x₀)`. The new pair solves the same
system with `C_s ≡ 1`, that is, `B · u = 1` (`StrongQS.exists_normalized`).

* `B × (u / C_s(ψ)) = ∇ψ / C_s(ψ) = ∇(G ∘ ψ)`;
* `B · (u / C_s(ψ)) = C_s(ψ) / C_s(ψ) = 1`;
* `∇ · (u / C_s(ψ)) = u (1 / C_s(ψ)) = −(C_s'(ψ) / C_s(ψ)²) u(ψ) = 0`, since
  `u(ψ) = ⟪B × u, u⟫ = 0`.

The primitive is `G s = ∫_{ψ(x₀)}^s dt / C_s(t)`. It is `C²` near `ψ(x₀)` because `1 / C_s` is
`C¹` there, which is why `C_s ∈ C¹` is assumed (`StrongQS` itself only asks that `C_s` be
differentiable). If `C_s(ψ)` vanishes identically no change is needed; that case is not stated.
-/

open scoped RealInnerProductSpace Topology
open InnerProductSpace Filter Metric Set MeasureTheory

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.QSLinear
open PlasmaLean.Fields PlasmaLean.Vacuum PlasmaLean.Fields.QSRank

theorem inner_cross_self_n (a u : Space) : ⟪u, cross a u⟫ = 0 := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    cross_apply, Matrix.cons_val]
  ring

theorem cross_smul_right_n (r : ℝ) (a b : Space) : cross a (r • b) = r • cross a b := by
  ext i
  fin_cases i <;> simp [cross, crossProduct]

/-- The gradient of `G ∘ ψ` is `G'(ψ) ∇ψ`. -/
theorem gradient_comp_of_hasDerivAt {G : ℝ → ℝ} {ψ : Space → ℝ} {x : Space} {d : ℝ}
    (hG : HasDerivAt G d (ψ x)) (hψ : DifferentiableAt ℝ ψ x) :
    gradient (fun y => G (ψ y)) x = d • gradient ψ x := by
  have h : HasFDerivAt (G ∘ ψ) (d • fderiv ℝ ψ x) x := hG.comp_hasFDerivAt x hψ.hasFDerivAt
  change (toDual ℝ Space).symm (fderiv ℝ (G ∘ ψ) x) = d • (toDual ℝ Space).symm (fderiv ℝ ψ x)
  rw [h.fderiv, map_smul]

/-- **A primitive of `1 / C_s`** near a point where `C_s ≠ 0`: on an open interval `I` about
`a`, `G' = 1 / C_s` and `G` is `C²`. -/
theorem exists_primitive_inv {Cs : ℝ → ℝ} (hCs : ContDiff ℝ 1 Cs) {a : ℝ} (ha : Cs a ≠ 0) :
    ∃ ε > 0, (∀ s ∈ ball a ε, Cs s ≠ 0) ∧ ∃ G : ℝ → ℝ,
      (∀ s ∈ ball a ε, HasDerivAt G (Cs s)⁻¹ s) ∧ ContDiffOn ℝ 2 G (ball a ε) := by
  obtain ⟨ε, hε, hne⟩ := Metric.eventually_nhds_iff_ball.mp
    (hCs.continuous.continuousAt.eventually_ne ha)
  refine ⟨ε, hε, hne, ?_⟩
  set f : ℝ → ℝ := fun t => (Cs t)⁻¹
  have hf : ContDiffOn ℝ 1 f (ball a ε) := hCs.contDiffOn.inv hne
  have hfc : ContinuousOn f (ball a ε) := hf.continuousOn
  have hpre : OrdConnected (ball a ε) := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  have ha' : a ∈ ball a ε := mem_ball_self hε
  have hder : ∀ s ∈ ball a ε, HasDerivAt (fun s => ∫ t in a..s, f t) (f s) s := fun s hs =>
    intervalIntegral.integral_hasDerivAt_right
      ((hfc.mono (hpre.uIcc_subset ha' hs)).intervalIntegrable)
      (hfc.stronglyMeasurableAtFilter isOpen_ball s hs)
      (hfc.continuousAt (isOpen_ball.mem_nhds hs))
  refine ⟨fun s => ∫ t in a..s, f t, hder, ?_⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_ball]
  refine ⟨fun s hs => (hder s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hf.congr fun s hs => (hder s hs).deriv

/-- **Normalising `B · u` to one** (paper, the remark after Prop. [strong]). If `StrongQS` holds
on the open set `T` with `C_s` of class `C¹`, and `C_s(ψ(x₀)) ≠ 0`, then on a ball about `x₀`
the generator `u / C_s(ψ)` and the potential `G ∘ ψ`, with `G' = 1 / C_s`, solve `StrongQS`
with `C_s ≡ 1`. -/
theorem StrongQS.exists_normalized {B u : Space → Space} {ψ : Space → ℝ} {Cs : ℝ → ℝ}
    {T : Set Space} (h : StrongQS B u ψ Cs T) (hT : IsOpen T) (hCs : ContDiff ℝ 1 Cs)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (hc : Cs (ψ x₀) ≠ 0) :
    ∃ r > 0, ball x₀ r ⊆ T ∧ ∃ G : ℝ → ℝ,
      (∀ x ∈ ball x₀ r, HasDerivAt G (Cs (ψ x))⁻¹ (ψ x)) ∧
      StrongQS B (fun x => (Cs (ψ x))⁻¹ • u x) (fun x => G (ψ x)) (fun _ => 1) (ball x₀ r) := by
  obtain ⟨ε, hε, hne, G, hG, hG2⟩ := exists_primitive_inv hCs hc
  have hψc : ContinuousAt ψ x₀ :=
    (h.psi_contDiff x₀ hx₀).continuousAt
  obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.mp hψc ε hε
  obtain ⟨r₀, hr₀, hr₀T⟩ := Metric.isOpen_iff.mp hT x₀ hx₀
  refine ⟨min δ r₀, lt_min hδ hr₀, fun x hx => hr₀T (ball_subset_ball (min_le_right _ _) hx),
    G, ?_⟩
  have hT' : ∀ x ∈ ball x₀ (min δ r₀), x ∈ T := fun x hx =>
    hr₀T (ball_subset_ball (min_le_right _ _) hx)
  have hI : ∀ x ∈ ball x₀ (min δ r₀), ψ x ∈ ball (ψ x₀) ε := fun x hx =>
    hδψ (lt_of_lt_of_le (mem_ball.mp hx) (min_le_left _ _))
  have hCne : ∀ x ∈ ball x₀ (min δ r₀), Cs (ψ x) ≠ 0 := fun x hx => hne _ (hI x hx)
  have hψd : ∀ x ∈ ball x₀ (min δ r₀), DifferentiableAt ℝ ψ x := fun x hx =>
    (h.psi_contDiff x (hT' x hx)).differentiableAt (by norm_num)
  have hΦd : ∀ x ∈ ball x₀ (min δ r₀), DifferentiableAt ℝ (fun y => (Cs (ψ y))⁻¹) x :=
    fun x hx => (((hCs.differentiable one_ne_zero) (ψ x)).comp x (hψd x hx)).inv (hCne x hx)
  refine ⟨fun x hx => hG _ (hI x hx), ⟨fun x hx => (hΦd x hx).smul (h.u_diff x (hT' x hx)),
    fun x hx => smul_ne_zero (inv_ne_zero (hCne x hx)) (h.u_ne x (hT' x hx)),
    fun x hx => (hG2.contDiffAt (isOpen_ball.mem_nhds (hI x hx))).comp x
      (h.psi_contDiff x (hT' x hx)),
    differentiable_const 1, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [cross_smul_right_n, h.cross_eq x (hT' x hx),
      gradient_comp_of_hasDerivAt (hG _ (hI x hx)) (hψd x hx)]
  · rw [inner_smul_right, h.inner_eq x (hT' x hx), inv_mul_cancel₀ (hCne x hx)]
  · rw [fieldDiv_smul (hΦd x hx) (h.u_diff x (hT' x hx)), h.div_eq x (hT' x hx), mul_zero,
      add_zero, along]
    -- `u(1/C_s(ψ)) = (1/C_s)'(ψ) · u(ψ)` and `u(ψ) = ⟪B × u, u⟫ = 0`
    have hg : HasDerivAt (fun t => (Cs t)⁻¹) (deriv (fun t => (Cs t)⁻¹) (ψ x)) (ψ x) :=
      (((hCs.differentiable one_ne_zero) (ψ x)).inv (hCne x hx)).hasDerivAt
    have hcomp := hg.comp_hasFDerivAt x (hψd x hx).hasFDerivAt
    change fderiv ℝ ((fun t => (Cs t)⁻¹) ∘ ψ) x (u x) = 0
    rw [hcomp.fderiv, FunLike.coe_smul, Pi.smul_apply, ← inner_gradient_left,
      ← h.cross_eq x (hT' x hx), real_inner_comm, inner_cross_self_n, smul_zero]

end PlasmaLean.Fields.QSLinear
