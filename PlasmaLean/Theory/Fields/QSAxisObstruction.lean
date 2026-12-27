/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSRankIdentity
public import PlasmaLean.Theory.Fields.QSLinearSystem
public import PlasmaLean.Theory.Fields.FieldDerivative

/-!
# From rotational symmetry to the impossibility of a regular magnetic axis

Source: the period-rigidity note (`sources/period-rigidity.pdf`), Section 16; assessment N-219.
The note's exterior theorem has two halves. The first (Sections 10–15) derives, for a decaying
vacuum field weakly quasisymmetric on an open set, a rotation generator `K` with `[K, B] = 0`
and `K · B = 0`. That half needs real analyticity and a multipole analysis and is not
formalized here (Q-40; numerical checks in N-219). The second half turns the symmetry into
impossibility statements. This module proves that second half, with the symmetry as hypotheses.

## Results

* `cross_eq_zero_of_perp_pair`: two vectors both orthogonal to `a` and `b`, with `a × b ≠ 0`, are
  parallel (`u × K = 0`). Hence (`generator_parallel`) wherever `dq ∧ dp ≠ 0`, a weak-QS
  generator `ξ` (which annihilates `q`, `p`) is parallel to any other vector field annihilating
  `q` and `p`, in particular to a rotation generator `K` of a symmetric field (note §16, first
  paragraph).
* `eq_smul_of_cross_eq_zero`: `ξ × K = 0` and `K ≠ 0` give `ξ = (⟪ξ, K⟫/⟪K, K⟫) K`.
* `gradient_ne_zero_of_weakQS` (**no regular axis**, project's `WeakQS` with a non-vanishing
  generator): if the generator is parallel to a nonvanishing `K` and `K × B ≠ 0` (true when
  `K · B = 0` and `B, K ≠ 0`), then `∇ψ ≠ 0`: the flux has no critical point off the axis.
* `hessian_rank_le_one` (**no regular axis**, the note's setting where the generator may
  vanish): with only `B × ξ = −∇ψ`, `ξ ∥ K`, `K ≠ 0` and `K × B ≠ 0` at a critical point, the
  Hessian of `ψ` has rank at most one there, so `ψ` has no Morse–Bott extremum along a closed
  axis (which needs rank two).
* `cross_ne_zero_of_inner_eq_zero`: `K · B = 0` with `B, K ≠ 0` gives `K × B ≠ 0`.
-/

open scoped RealInnerProductSpace
open InnerProductSpace WithLp

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.QSRank

open PlasmaLean.Vacuum

/-- Vector triple product in the form `n × (n × u) = ⟪n, u⟫ n − ⟪n, n⟫ u`. -/
theorem cross_cross_left (n u : Space) :
    cross n (cross n u) = ⟪n, u⟫ • n - ⟪n, n⟫ • u := by
  have hi : ∀ a b : Space, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [hi n u, hi n n]
  ext i
  fin_cases i <;> simp [cross, crossProduct] <;> ring

theorem cross_smul_l (a : ℝ) (u v : Space) : cross (a • u) v = a • cross u v := by
  rw [← crossBilinear_apply, map_smul]
  rfl

theorem cross_smul_r (a : ℝ) (u v : Space) : cross u (a • v) = a • cross u v := by
  simp only [← crossBilinear_apply, map_smul]

theorem cross_self' (n : Space) : cross n n = 0 := by
  simp [cross, cross_self]

theorem cross_anticomm' (u v : Space) : cross u v = -cross v u := by
  simp only [cross]
  rw [← cross_anticomm, toLp_neg]

/-- `(a n) × (b n) = 0`. -/
theorem cross_smul_smul_self (a b : ℝ) (n : Space) : cross (a • n) (b • n) = 0 := by
  rw [cross_smul_l, cross_smul_r, cross_self', smul_zero, smul_zero]

/-- If `n × u = 0` and `n × K = 0` with `n ≠ 0`, then `u × K = 0`. -/
theorem cross_eq_zero_of_parallel_common {n u K : Space} (hn : n ≠ 0)
    (hu : cross n u = 0) (hK : cross n K = 0) : cross u K = 0 := by
  have hnn : 0 < ⟪n, n⟫ := real_inner_self_pos.mpr hn
  have eu : ⟪n, n⟫ • u = ⟪n, u⟫ • n := by
    have := cross_cross_left n u; rw [hu] at this
    have h0 : cross n (0 : Space) = 0 := by ext i; fin_cases i <;> simp [cross, crossProduct]
    rw [h0] at this
    exact (sub_eq_zero.mp this.symm).symm
  have eK : ⟪n, n⟫ • K = ⟪n, K⟫ • n := by
    have := cross_cross_left n K; rw [hK] at this
    have h0 : cross n (0 : Space) = 0 := by ext i; fin_cases i <;> simp [cross, crossProduct]
    rw [h0] at this
    exact (sub_eq_zero.mp this.symm).symm
  have hcr : ∀ v w : Space, cross (⟪n, n⟫ • v) (⟪n, n⟫ • w) = (⟪n, n⟫ * ⟪n, n⟫) • cross v w := by
    intro v w; ext i; fin_cases i <;> simp [cross, crossProduct] <;> ring
  have hnn' : cross (⟪n, u⟫ • n) (⟪n, K⟫ • n) = 0 := cross_smul_smul_self _ _ n
  have key := hcr u K
  rw [eu, eK, hnn'] at key
  have hne : ⟪n, n⟫ * ⟪n, n⟫ ≠ 0 := by positivity
  exact (smul_eq_zero.mp key.symm).resolve_left hne

/-- A vector orthogonal to both `a` and `b` is parallel to `a × b`: `(a × b) × u = 0`. -/
theorem cross_cross_eq_zero_of_perp {a b u : Space} (ha : ⟪u, a⟫ = 0) (hb : ⟪u, b⟫ = 0) :
    cross (cross a b) u = 0 := by
  have h : cross (cross a b) u = ⟪u, a⟫ • b - ⟪u, b⟫ • a := by
    ext i
    fin_cases i <;> simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
  rw [h, ha, hb, zero_smul, zero_smul, sub_zero]

/-- Two vectors orthogonal to both `a` and `b`, with `a × b ≠ 0`, are parallel. -/
theorem cross_eq_zero_of_perp_pair {a b u K : Space} (hab : cross a b ≠ 0)
    (hua : ⟪u, a⟫ = 0) (hub : ⟪u, b⟫ = 0) (hKa : ⟪K, a⟫ = 0) (hKb : ⟪K, b⟫ = 0) :
    cross u K = 0 :=
  cross_eq_zero_of_parallel_common hab (cross_cross_eq_zero_of_perp hua hub)
    (cross_cross_eq_zero_of_perp hKa hKb)

/-- **Generator alignment** (note §16): where `∇q × ∇p ≠ 0`, two vector fields that both
annihilate `q = |B|²` and `p = B · ∇q` (a weak-QS generator, and a rotation generator of a
symmetric field) are parallel. -/
theorem generator_parallel {B ξ K : Space → Space} {x : Space}
    (hqp : cross (gradient (qB B) x) (gradient (pB B) x) ≠ 0)
    (hξq : along ξ (qB B) x = 0) (hξp : along ξ (pB B) x = 0)
    (hKq : along K (qB B) x = 0) (hKp : along K (pB B) x = 0) : cross (ξ x) (K x) = 0 := by
  rw [along_eq_inner] at hξq hξp hKq hKp
  exact cross_eq_zero_of_perp_pair hqp hξq hξp hKq hKp

/-- `ξ × K = 0` with `K ≠ 0` gives `ξ = (⟪ξ, K⟫ / ⟪K, K⟫) K`. -/
theorem eq_smul_of_cross_eq_zero {ξ K : Space} (hK : K ≠ 0) (h : cross ξ K = 0) :
    ξ = (⟪ξ, K⟫ / ⟪K, K⟫) • K := by
  have hKK : ⟪K, K⟫ ≠ 0 := (real_inner_self_pos.mpr hK).ne'
  have h' : cross K ξ = 0 := by
    have : cross K ξ = -cross ξ K := by
      ext i; fin_cases i <;> simp [cross, crossProduct] <;> ring
    rw [this, h, neg_zero]
  have e := cross_cross_left K ξ
  rw [h'] at e
  have h0 : cross K (0 : Space) = 0 := by ext i; fin_cases i <;> simp [cross, crossProduct]
  rw [h0] at e
  have e2 : ⟪K, K⟫ • ξ = ⟪K, ξ⟫ • K := (sub_eq_zero.mp e.symm).symm
  rw [real_inner_comm ξ K] at e2
  calc ξ = ⟪K, K⟫⁻¹ • (⟪K, K⟫ • ξ) := by rw [smul_smul, inv_mul_cancel₀ hKK, one_smul]
    _ = (⟪ξ, K⟫ / ⟪K, K⟫) • K := by rw [e2, smul_smul, div_eq_inv_mul]

/-- `K · B = 0` with `B, K ≠ 0` gives `K × B ≠ 0`. -/
theorem cross_ne_zero_of_inner_eq_zero {K B : Space} (hK : K ≠ 0) (hB : B ≠ 0)
    (h : ⟪K, B⟫ = 0) : cross K B ≠ 0 := by
  intro hc
  have hlag : ‖cross K B‖ ^ 2 = ‖K‖ ^ 2 * ‖B‖ ^ 2 - ⟪K, B⟫ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [hc, h, norm_zero] at hlag
  have : ‖K‖ ^ 2 * ‖B‖ ^ 2 = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hK (norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1))
  · exact hB (norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1))

/-- **No critical point off the axis.** If `B` is weakly quasisymmetric on `T` (with the
project's non-vanishing generator), the generator is parallel to a nonvanishing field `K`, and
`K × B ≠ 0` at `x ∈ T`, then `∇ψ(x) ≠ 0`. With the rotation generator `K` of the exterior theorem
(`K · B = 0`), the flux has no critical point off the rotation axis, so there is no magnetic axis
along which `ψ` is extremal. -/
theorem gradient_ne_zero_of_weakQS {B ξ K : Space → Space} {ψ : Space → ℝ} {T : Set Space}
    (h : WeakQS B ξ ψ T) {x : Space} (hx : x ∈ T) (hpar : cross (ξ x) (K x) = 0)
    (hK : K x ≠ 0) (hN : cross (K x) (B x) ≠ 0) : gradient ψ x ≠ 0 := by
  intro h0
  obtain ⟨c, hξ⟩ : ∃ c : ℝ, ξ x = c • K x := ⟨_, eq_smul_of_cross_eq_zero hK hpar⟩
  have e1 : gradient ψ x = c • cross (K x) (B x) := by
    rw [← neg_neg (gradient ψ x), ← h.cross_eq x hx, hξ, cross_smul_r,
      cross_anticomm' (B x) (K x), smul_neg, neg_neg]
  rw [h0] at e1
  have hc : c = 0 := (smul_eq_zero.mp e1.symm).resolve_right hN
  apply h.xi_ne x hx
  rw [hξ, hc, zero_smul]

/-- **The Hessian at a critical point has rank at most one** (note §16, in the note's setting
where the generator may vanish). Suppose only the quasisymmetry equation `B × ξ = −∇ψ` holds on
the open set `T`, the generator is parallel to a nonvanishing field `K` there (`ξ × K = 0`),
`B`, `ξ`, `K` are differentiable on `T`, and `x₀ ∈ T` is a critical point of `ψ` with
`K × B ≠ 0`. Then any two values of the Hessian of `ψ` at `x₀` are parallel. A magnetic axis
along which `ψ` has a Morse–Bott extremum needs a Hessian of rank two transverse to the axis, so
it is impossible. (`Sanity.QSAxisObstruction` gives an instance meeting all hypotheses.) -/
theorem hessian_rank_le_one {B ξ K : Space → Space} {ψ : Space → ℝ} {T : Set Space}
    (hT : IsOpen T) (hcr : ∀ y ∈ T, cross (B y) (ξ y) = -gradient ψ y)
    (hpar : ∀ y ∈ T, cross (ξ y) (K y) = 0)
    (hK : ∀ y ∈ T, K y ≠ 0) (hBd : ∀ y ∈ T, DifferentiableAt ℝ B y)
    (hξd : ∀ y ∈ T, DifferentiableAt ℝ ξ y)
    (hKd : ∀ y ∈ T, DifferentiableAt ℝ K y) {x₀ : Space} (hx₀ : x₀ ∈ T)
    (hcrit : gradient ψ x₀ = 0) (hN : cross (K x₀) (B x₀) ≠ 0)
    (v w : Space) :
    cross (fderiv ℝ (gradient ψ) x₀ v) (fderiv ℝ (gradient ψ) x₀ w) = 0 := by
  set c : Space → ℝ := fun y => ⟪ξ y, K y⟫ / ⟪K y, K y⟫
  set N : Space → Space := fun y => cross (K y) (B y)
  have hgrad : ∀ y ∈ T, gradient ψ y = c y • N y := by
    intro y hy
    have hξ : ξ y = c y • K y := eq_smul_of_cross_eq_zero (hK y hy) (hpar y hy)
    rw [← neg_neg (gradient ψ y), ← hcr y hy, hξ, cross_smul_r, cross_anticomm' (B y) (K y),
      smul_neg, neg_neg]
  have hKK : ⟪K x₀, K x₀⟫ ≠ 0 := (real_inner_self_pos.mpr (hK x₀ hx₀)).ne'
  have hcd : DifferentiableAt ℝ c x₀ := by
    have hc : c = fun y => ⟪ξ y, K y⟫ * (⟪K y, K y⟫)⁻¹ := by
      funext y; simp [c, div_eq_mul_inv]
    rw [hc]
    exact ((hξd x₀ hx₀).inner ℝ (hKd x₀ hx₀)).mul
      (((hKd x₀ hx₀).inner ℝ (hKd x₀ hx₀)).inv hKK)
  have hNd : DifferentiableAt ℝ N x₀ := by
    have hN' : N = fun y => crossBilinear (K y) (B y) := by
      funext y; simp [N, crossBilinear_apply]
    rw [hN']
    exact (crossBilinear.differentiableAt.comp x₀ (hKd x₀ hx₀)).clm_apply (hBd x₀ hx₀)
  have hc0 : c x₀ = 0 := by
    have := hgrad x₀ hx₀
    rw [hcrit] at this
    exact (smul_eq_zero.mp this.symm).resolve_right hN
  have hev : gradient ψ =ᶠ[nhds x₀] fun y => c y • N y :=
    Filter.eventually_of_mem (hT.mem_nhds hx₀) hgrad
  have hD : fderiv ℝ (gradient ψ) x₀ =
      c x₀ • fderiv ℝ N x₀ + (fderiv ℝ c x₀).smulRight (N x₀) := by
    rw [hev.fderiv_eq]
    exact (hcd.hasFDerivAt.smul hNd.hasFDerivAt).fderiv
  rw [hD, hc0]
  change cross ((0 : ℝ) • fderiv ℝ N x₀ v + fderiv ℝ c x₀ v • N x₀)
    ((0 : ℝ) • fderiv ℝ N x₀ w + fderiv ℝ c x₀ w • N x₀) = 0
  simp only [zero_smul, zero_add]
  exact cross_smul_smul_self _ _ _

end PlasmaLean.Fields.QSRank
