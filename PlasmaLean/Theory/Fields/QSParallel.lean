/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ZonalHarmonic
public import PlasmaLean.Theory.Fields.ExteriorRigidity
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Weak generators are parallel to the rotation field (paper, Proposition [parallel])

Under the hypotheses of the exterior rigidity theorem the field `B` is symmetric under a
rotation field `K y = a × (y − c)`. Here we show that `∇q × ∇p` (with `q = |B|²`, `p = B · ∇q`)
does not vanish identically on `D`; hence it is nonzero on an open dense subset of `D`. Both a
weak generator `ξ` and `K` annihilate `q` and `p`, so `ξ × K = 0` on that dense set and hence
everywhere on the patch `T` where weak quasisymmetry holds. If `B` and `ξ` are nonzero, `∇ψ`
cannot vanish off the axis.

The nonvanishing of `∇q × ∇p` is proved through the leading multipole, which is (after a
rotation) a multiple of `∇(‖x‖^(−(2L+1)) Z_L)` with `Z_L` the zonal harmonic (`ZonalHarmonic`).
For this field the identity `∇q × ∇p ≡ 0` together with the Euler relations
`x · ∇q = −(2L+4) q`, `x · ∇p = −(3L+7) p` would make `p q^(−s)`, `s = (3L+7)/(2L+4)`, constant
on `ℝ³ ∖ 0`. Comparing the values at the north pole with those at the south pole (`L` odd) or on
the equator (`L` even) gives a contradiction. This replaces the paper's computation near the
north pole.
-/

open MvPolynomial Filter Topology InnerProductSpace
open scoped RealInnerProductSpace Gradient

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank PlasmaLean.Fields.Zonal Matrix
open PlasmaLean.Fields.NullCone (Bf Poly evv Vp Sp Xv grad aP bP)

/-! ## The operator `∇q × ∇p` -/

/-- `∇q × ∇p` for `q = |B|²` and `p = B · ∇q`. -/
def crossQP (B : Space → Space) (x : Space) : Space :=
  cross (∇ (qB B) x) (∇ (pB B) x)

theorem crossQP_congr {B₁ B₂ : Space → Space} {x : Space} (hB : B₁ =ᶠ[𝓝 x] B₂) :
    crossQP B₁ x = crossQP B₂ x := by
  have hq : qB B₁ =ᶠ[𝓝 x] qB B₂ := qB_congr hB
  have hp : pB B₁ =ᶠ[𝓝 x] pB B₂ := along_congr hB hq
  simp only [crossQP, gradient, hq.fderiv_eq, hp.fderiv_eq]

/-- **Scaling of `∇q × ∇p`.** -/
theorem crossQP_smul_comp {B : Space → Space} {c e : ℝ} (hc : c ≠ 0) (he : e ≠ 0) (x : Space) :
    crossQP (fun z => c • B (e • z)) x = (c ^ 5 * e ^ 3) • crossQP B (e • x) := by
  have hq : qB (fun z => c • B (e • z)) = fun z => c ^ 2 * qB B (e • z) := by
    funext z
    simp only [qB, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hp : pB (fun z => c • B (e • z)) = fun z => (c ^ 3 * e) * pB B (e • z) := by
    funext z
    rw [pB, hq, along_smul_comp (pow_ne_zero 2 hc), pB]
    ring
  rw [crossQP, hq, hp, gradient_mul_comp (pow_ne_zero 2 hc),
    gradient_mul_comp (mul_ne_zero (pow_ne_zero 3 hc) he), cross_smul_l, cross_smul_r, smul_smul,
    crossQP]
  congr 1
  ring

theorem covariant_crossQP : Covariant crossQP where
  congr h := crossQP_congr h
  scale B c e x hc he h := by rw [crossQP_smul_comp hc he, h, smul_zero]
  param hΦ hx :=
    ((hΦ.qB.gradient).bilinear crossBilinear (hΦ.along hΦ.qB).gradient).continuousAt_param hx

/-- **Equivariance of `∇q × ∇p`** under rotations. -/
theorem crossQP_conj {ρ : Space ≃ₗᵢ[ℝ] Space} (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b))
    (B : Space → Space) (x : Space) : crossQP (conjField ρ B) x = ρ.symm (crossQP B (ρ x)) := by
  rw [crossQP, qB_conj, pB_conj, gradient_comp_rot, gradient_comp_rot, crossQP]
  apply ρ.injective
  rw [hρ, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-! ## Vector algebra -/

/-- If `g × h = 0`, `x · g ≠ 0` and `x · (α h − β g) = 0`, then `α h − β g = 0`. -/
theorem smul_sub_eq_zero_of_cross {g h x : Space} {α β : ℝ} (hc : cross g h = 0)
    (hg : ⟪x, g⟫ ≠ 0) (hW : ⟪x, α • h - β • g⟫ = 0) : α • h - β • g = 0 := by
  have c0 := congrArg (fun v : Space => v 0) hc
  have c1 := congrArg (fun v : Space => v 1) hc
  have c2 := congrArg (fun v : Space => v 2) hc
  simp only [cross, PiLp.toLp_apply, cross_apply, Matrix.cons_val, PiLp.zero_apply] at c0 c1 c2
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hg hW
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  refine (mul_eq_zero.mp (?_ : _ * (x 0 * g 0 + x 1 * g 1 + x 2 * g 2) = 0)).resolve_right
    (by simpa [mul_comm] using hg)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    linear_combination g 0 * hW + α * (x 2 * c1 - x 1 * c2)
  · simp only [Fin.mk_one, Fin.isValue]
    linear_combination g 1 * hW + α * (x 0 * c2 - x 2 * c0)
  · simp only [Fin.reduceFinMk, Fin.isValue]
    linear_combination g 2 * hW + α * (x 1 * c0 - x 0 * c1)

/-- If `u · g = u · h = 0`, then `u × (g × h) = 0`. -/
theorem cross_cross_eq_zero {u g h : Space} (hg : ⟪u, g⟫ = 0) (hh : ⟪u, h⟫ = 0) :
    cross u (cross g h) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hg hh
  ext i
  fin_cases i
  · simp [cross, cross_apply]; linear_combination g 0 * hh - h 0 * hg
  · simp [cross, cross_apply]; linear_combination g 1 * hh - h 1 * hg
  · simp [cross, cross_apply]; linear_combination g 2 * hh - h 2 * hg
/-! ## The field `Bf L H` -/

theorem norm_pow_split {x : Space} (hx : x ≠ 0) (e : ℕ) :
    ‖x‖ ^ (-(e : ℝ)) = ‖x‖ ^ (-(e : ℝ) - 2) * ‖x‖ ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hx)]; norm_num

theorem inner_evv_Xv (x : Space) (P : Fin 3 → Poly) : ⟪x, evv x P⟫ = eval x (Xv ⬝ᵥ P) := by
  have h := NullCone.inner_evv x Xv P
  rwa [NullCone.evv_Xv] at h

theorem cross_evv (x : Space) (P Q : Fin 3 → Poly) :
    cross (evv x P) (evv x Q) = evv x (P ⨯₃ Q) := by
  ext i
  fin_cases i <;> simp [cross, cross_apply, evv]

section Field

variable {L : ℕ} {H : Poly} (hH : H.IsHomogeneous L)
include hH

theorem gradient_qB_Bf {x : Space} (hx : x ≠ 0) :
    ∇ (qB (Bf L H)) x = ‖x‖ ^ (-((4 * L + 4 : ℕ) : ℝ) - 2) • evv x (aP L H) := by
  rw [NullCone.gradient_of_eq (fun z hz => NullCone.qB_Bf hH hz) hx, NullCone.hgrad_Q1p]

theorem gradient_pB_Bf {x : Space} (hx : x ≠ 0) :
    ∇ (pB (Bf L H)) x = ‖x‖ ^ (-((6 * L + 7 : ℕ) : ℝ) - 2) • evv x (bP L H) := by
  rw [NullCone.gradient_of_eq (fun z hz => NullCone.pB_Bf hH hz) hx, NullCone.hgrad_P1p]

/-- Euler relation for `q`. -/
theorem inner_gradient_qB_Bf {x : Space} (hx : x ≠ 0) :
    ⟪x, ∇ (qB (Bf L H)) x⟫ = -(2 * (L : ℝ) + 4) * qB (Bf L H) x := by
  rw [gradient_qB_Bf hH hx, inner_smul_right, inner_evv_Xv, NullCone.dot_x_a_poly hH,
    NullCone.qB_Bf hH hx, norm_pow_split hx]
  simp [NullCone.eval_Sp]
  ring

/-- Euler relation for `p`. -/
theorem inner_gradient_pB_Bf {x : Space} (hx : x ≠ 0) :
    ⟪x, ∇ (pB (Bf L H)) x⟫ = -(3 * (L : ℝ) + 7) * pB (Bf L H) x := by
  rw [gradient_pB_Bf hH hx, inner_smul_right, inner_evv_Xv, NullCone.dot_x_b_poly hH,
    NullCone.pB_Bf hH hx, norm_pow_split hx]
  simp [NullCone.eval_Sp]
  ring

theorem eval_euler (x : Space) : ∑ i, x i * eval x (pderiv i H) = L * eval x H := by
  have h := congrArg (eval x) hH.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using h

omit hH in
theorem evv_Vp_apply (x : Space) (i : Fin 3) :
    evv x (Vp L H) i = ‖x‖ ^ 2 * eval x (pderiv i H) - (2 * L + 1) * eval x H * x i := by
  simp [Vp, NullCone.grad, Xv, NullCone.eval_Sp]

/-- `B = ∇(‖x‖^(−(2L+1)) H)` vanishes only where `H` has a singular zero. -/
theorem Bf_ne_zero {x : Space} (hx : x ≠ 0)
    (hs : eval x H = 0 → ∃ i, eval x (pderiv i H) ≠ 0) : Bf L H x ≠ 0 := by
  intro h0
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv : evv x (Vp L H) = 0 := by
    rw [NullCone.Bf] at h0
    exact (smul_eq_zero.mp h0).resolve_left (Real.rpow_pos_of_pos hpos _).ne'
  have hc : ∀ i, ‖x‖ ^ 2 * eval x (pderiv i H) - (2 * L + 1) * eval x H * x i = 0 := fun i => by
    rw [← evv_Vp_apply, hv, PiLp.zero_apply]
  have hn : ‖x‖ ^ 2 = ∑ i, x i * x i := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i, x i * (‖x‖ ^ 2 * eval x (pderiv i H) - (2 * L + 1) * eval x H * x i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hc i, mul_zero]
  have hH0 : eval x H = 0 := by
    have e1 : ∑ i, x i * (‖x‖ ^ 2 * eval x (pderiv i H) - (2 * L + 1) * eval x H * x i) =
        ‖x‖ ^ 2 * (∑ i, x i * eval x (pderiv i H)) -
          (2 * L + 1) * eval x H * ∑ i, x i * x i := by
      simp only [Fin.sum_univ_three]; ring
    rw [e1, eval_euler hH, ← hn] at hsum
    have : -((L : ℝ) + 1) * ‖x‖ ^ 2 * eval x H = 0 := by linear_combination hsum
    have hL : -((L : ℝ) + 1) * ‖x‖ ^ 2 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
    exact (mul_eq_zero.mp this).resolve_left hL
  obtain ⟨i, hi⟩ := hs hH0
  have := hc i
  rw [hH0, mul_zero, zero_mul, sub_zero] at this
  exact hi ((mul_eq_zero.mp this).resolve_left (by positivity))

omit hH in
/-- At a unit point where `∇H` is radial, `B = −(L+1) H(u) u`. -/
theorem Bf_radial {u : Space} (hu : ‖u‖ = 1)
    (hrad : ∀ i, eval u (pderiv i H) = L * eval u H * u i) :
    Bf L H u = (-((L : ℝ) + 1) * eval u H) • u := by
  rw [NullCone.Bf, hu, Real.one_rpow, one_smul]
  ext i
  rw [evv_Vp_apply, hrad, hu]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

end Field

/-! ## Constancy of `p q^(−s)` -/

theorem fderiv_apply_eq_inner {f : Space → ℝ} (x v : Space) : fderiv ℝ f x v = ⟪∇ f x, v⟫ := by
  rw [gradient, toDual_symm_apply]

/-- If `∇q × ∇p = 0` and `q, p` satisfy Euler relations of degrees `a ≠ 0` and `b`, then
`p q^(−b/a)` is constant on every connected open set where `q > 0`. -/
theorem const_of_cross_euler {q p : Space → ℝ} {U : Set Space} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hqd : ∀ x ∈ U, DifferentiableAt ℝ q x)
    (hpd : ∀ x ∈ U, DifferentiableAt ℝ p x) (hpos : ∀ x ∈ U, 0 < q x) {a b : ℝ} (ha : a ≠ 0)
    (hEq : ∀ x ∈ U, ⟪x, ∇ q x⟫ = a * q x) (hEp : ∀ x ∈ U, ⟪x, ∇ p x⟫ = b * p x)
    (hc : ∀ x ∈ U, cross (∇ q x) (∇ p x) = 0) {x y : Space} (hx : x ∈ U) (hy : y ∈ U) :
    p x * q x ^ (-(b / a)) = p y * q y ^ (-(b / a)) := by
  set s := b / a with hs
  have hF : ∀ z ∈ U, HasFDerivAt (fun w => p w * q w ^ (-s))
      (p z • ((-s) * q z ^ (-s - 1)) • fderiv ℝ q z + q z ^ (-s) • fderiv ℝ p z) z :=
    fun z hz => (hpd z hz).hasFDerivAt.mul
      ((hqd z hz).hasFDerivAt.rpow_const (Or.inl (hpos z hz).ne'))
  refine hU.is_const_of_fderiv_eq_zero hUc (fun z hz => (hF z hz).differentiableAt
    |>.differentiableWithinAt) (fun z hz => ?_) hx hy
  rw [(hF z hz).fderiv]
  have hq := hpos z hz
  -- `W = q ∇p − s p ∇q = 0`
  have hW : q z • ∇ p z - (s * p z) • ∇ q z = 0 := by
    refine smul_sub_eq_zero_of_cross (x := z) (hc z hz) ?_ ?_
    · rw [hEq z hz]; exact mul_ne_zero ha hq.ne'
    · rw [inner_sub_right, inner_smul_right, inner_smul_right, hEq z hz, hEp z hz, hs]
      field_simp
      ring
  have hr : q z ^ (-s) = q z ^ (-s - 1) * q z := by
    have := Real.rpow_add_one hq.ne' (-s - 1)
    rwa [show -s - 1 + 1 = -s by ring] at this
  ext v
  have hv := congrArg (fun w => ⟪w, v⟫) hW
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left] at hv
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_apply_eq_inner, zero_apply,
    Pi.zero_apply]
  rw [hr]
  linear_combination q z ^ (-s - 1) * hv

/-- If `(z w₀)³ ((z w₀)²)^(−s) = w₀³ (w₀²)^(−s)` with `w₀ ≠ 0` and `3 − 2s ≠ 0`, then `z = 1`. -/
theorem eq_one_of_rpow_eq {w₀ z s : ℝ} (hw : w₀ ≠ 0) (hs : 3 - 2 * s ≠ 0)
    (h : (z * w₀) ^ 3 * ((z * w₀) ^ 2) ^ (-s) = w₀ ^ 3 * (w₀ ^ 2) ^ (-s)) : z = 1 := by
  have hK : 0 < (w₀ ^ 2) ^ (-s) := Real.rpow_pos_of_pos (by positivity) _
  rw [mul_pow, mul_pow, Real.mul_rpow (sq_nonneg _) (sq_nonneg _)] at h
  have h1 : z ^ 3 * (z ^ 2) ^ (-s) = 1 := by
    have hK' : w₀ ^ 3 * (w₀ ^ 2) ^ (-s) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hw) hK.ne'
    apply mul_right_cancel₀ hK'
    linear_combination h
  have hz : 0 < z := by
    rcases lt_trichotomy z 0 with hz | hz | hz
    · have h2 : 0 < (z ^ 2) ^ (-s) := Real.rpow_pos_of_pos (by nlinarith) _
      have h3 : z ^ 3 < 0 := Odd.pow_neg (by decide) hz
      nlinarith
    · rw [hz] at h1; norm_num at h1
    · exact hz
  have e1 : (z ^ 2) ^ (-s) = z ^ (2 * -s) := by
    rw [Real.rpow_mul hz.le]; norm_cast
  have e2 : z ^ 3 = z ^ (3 : ℝ) := by norm_cast
  rw [e1, e2, ← Real.rpow_add hz] at h1
  have := Real.rpow_rpow_inv hz.le (show (3 : ℝ) + 2 * -s ≠ 0 by
    intro h0; exact hs (by linarith))
  rw [h1, Real.one_rpow] at this
  exact this.symm

/-! ## The zonal multipole: `∇q × ∇p ≢ 0` -/

theorem norm_toLp_eq_one {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    ‖(WithLp.toLp 2 v : Space)‖ = 1 := by
  have h : ‖(WithLp.toLp 2 v : Space)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_three] using hv
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- The values of `q` and `p` at a unit point where `∇H` is radial. -/
theorem qB_pB_radial {L : ℕ} {H : Poly} (hH : H.IsHomogeneous L) {u : Space} (hu : ‖u‖ = 1)
    (hrad : ∀ i, eval u (pderiv i H) = L * eval u H * u i) :
    qB (Bf L H) u = (((L : ℝ) + 1) * eval u H) ^ 2 ∧
      pB (Bf L H) u = (2 * L + 4) * (((L : ℝ) + 1) * eval u H) ^ 3 := by
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hq : qB (Bf L H) u = (((L : ℝ) + 1) * eval u H) ^ 2 := by
    rw [qB, Bf_radial hu hrad, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨hq, ?_⟩
  rw [pB, along_eq_inner, Bf_radial hu hrad, inner_smul_left, inner_gradient_qB_Bf hH hu0, hq,
    RCLike.conj_to_real]
  ring

/-- A unit point, other than the north pole, where `∇Z_L` is radial and `Z_L ≠ 1`: the south
pole for odd `L`, a point of the equator for even `L ≥ 2`. -/
theorem exists_radial_point {L : ℕ} (hL : 1 ≤ L) :
    ∃ u : Space, ‖u‖ = 1 ∧ (∀ i, eval u (pderiv i (zonal L)) = L * eval u (zonal L) * u i) ∧
      eval u (zonal L) ≠ 1 := by
  obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' L
  · refine ⟨WithLp.toLp 2 ![1, 0, 0], norm_toLp_eq_one (by simp), fun i => ?_, ?_⟩
    · simpa using radial_equator M i
    · have h := abs_zc_half_lt_one (M := M) (by omega)
      simp only [eval_zonal_equator]
      intro h1; rw [h1] at h; norm_num at h
  · refine ⟨WithLp.toLp 2 ![0, 0, -1], norm_toLp_eq_one (by simp), fun i => ?_, ?_⟩
    · simpa using radial_pole (2 * M + 1) (σ := -1) (by norm_num) i
    · simp only [eval_zonal_neg_pole]
      rw [pow_succ, pow_mul]; norm_num

/-- **For the zonal multipole, `∇q × ∇p` does not vanish outside any ball.** -/
theorem crossQP_Bf_zonal_ne {L : ℕ} (hL : 1 ≤ L) {k : ℝ} (hk : k ≠ 0) (ρ : ℝ) :
    ¬ ∀ x : Space, ρ < ‖x‖ → crossQP (Bf L (C k * zonal L)) x = 0 := by
  intro hfar
  set H : Poly := C k * zonal L with hHdef
  have hH : H.IsHomogeneous L := by
    have := (isHomogeneous_C (Fin 3) k).mul (isHomogeneous_zonal L)
    rwa [zero_add] at this
  -- the polynomial form of `∇q × ∇p`
  have hfac : ∀ x : Space, x ≠ 0 → crossQP (Bf L H) x =
      (‖x‖ ^ (-((4 * L + 4 : ℕ) : ℝ) - 2) * ‖x‖ ^ (-((6 * L + 7 : ℕ) : ℝ) - 2)) •
        evv x (aP L H ⨯₃ bP L H) := by
    intro x hx
    rw [crossQP, gradient_qB_Bf hH hx, gradient_pB_Bf hH hx, cross_smul_l, cross_smul_r,
      smul_smul, cross_evv]
  have hpoly : aP L H ⨯₃ bP L H = 0 := by
    funext i
    refine NullCone.poly_eq_zero_of_eval (ρ := max ρ 0) fun x hx => ?_
    have hx0 : x ≠ 0 := norm_pos_iff.mp ((le_max_right _ _).trans_lt hx)
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h := hfar x ((le_max_left _ _).trans_lt hx)
    rw [hfac x hx0] at h
    have hc : ‖x‖ ^ (-((4 * L + 4 : ℕ) : ℝ) - 2) * ‖x‖ ^ (-((6 * L + 7 : ℕ) : ℝ) - 2) ≠ 0 := by
      positivity
    have := congrArg (fun v : Space => v i) ((smul_eq_zero.mp h).resolve_left hc)
    simpa [evv] using this
  have hcross : ∀ x ∈ ({0}ᶜ : Set Space), cross (∇ (qB (Bf L H)) x) (∇ (pB (Bf L H)) x) = 0 := by
    intro x hx
    have h := hfac x hx
    rw [crossQP, hpoly] at h
    rw [h]
    ext i
    simp [evv]
  -- `B` has no zeros off the origin
  have hBne : ∀ x : Space, x ≠ 0 → Bf L H x ≠ 0 := fun x hx => Bf_ne_zero hH hx fun h0 => by
    have hZ : eval x (zonal L) = 0 := by
      simpa [hHdef, hk] using h0
    have hx' : WithLp.ofLp x ≠ 0 := fun h => hx (by
      simpa using congrArg (WithLp.toLp 2) h)
    obtain ⟨i, hi⟩ := exists_pderiv_zonal_ne L hx' hZ
    exact ⟨i, by simp [hHdef, hk, hi]⟩
  have hqpos : ∀ x ∈ ({0}ᶜ : Set Space), 0 < qB (Bf L H) x := fun x hx => by
    rw [qB]
    exact pow_pos (norm_pos_iff.mpr (hBne x hx)) 2
  have hqd : ∀ x ∈ ({0}ᶜ : Set Space), DifferentiableAt ℝ (qB (Bf L H)) x := fun x hx =>
    ((NullCone.hasGradientAt_normPow_mul _ _ hx).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => NullCone.qB_Bf hH hy)).differentiableAt
  have hpd : ∀ x ∈ ({0}ᶜ : Set Space), DifferentiableAt ℝ (pB (Bf L H)) x := fun x hx =>
    ((NullCone.hasGradientAt_normPow_mul _ _ hx).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => NullCone.pB_Bf hH hy)).differentiableAt
  have hconn : IsPreconnected ({0}ᶜ : Set Space) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num) 0).2
  have ha : -(2 * (L : ℝ) + 4) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hC := fun {x y : Space} (hx : x ∈ ({0}ᶜ : Set Space)) (hy : y ∈ ({0}ᶜ : Set Space)) =>
    const_of_cross_euler isOpen_compl_singleton hconn hqd hpd hqpos ha
      (fun x hx => inner_gradient_qB_Bf hH hx) (fun x hx => inner_gradient_pB_Bf hH hx) hcross
      hx hy
  -- the two points
  have hradH : ∀ u : Space, (∀ i, eval u (pderiv i (zonal L)) = L * eval u (zonal L) * u i) →
      ∀ i, eval u (pderiv i H) = L * eval u H * u i := fun u hu i => by
    simp only [hHdef, pderiv_C_mul, map_mul, eval_C, hu i]
    ring
  set e3 : Space := WithLp.toLp 2 ![0, 0, 1] with he3
  have he3n : ‖e3‖ = 1 := norm_toLp_eq_one (by simp)
  have he3r : ∀ i, eval e3 (pderiv i (zonal L)) = L * eval e3 (zonal L) * e3 i := fun i => by
    simpa using radial_pole L (σ := 1) (by norm_num) i
  have he3Z : eval e3 (zonal L) = 1 := by simp [he3, eval_zonal_pole]
  obtain ⟨u, hun, hur, huZ⟩ := exists_radial_point hL
  have h0 : e3 ∈ ({0}ᶜ : Set Space) := fun h => by
    rw [Set.mem_singleton_iff] at h; rw [h, norm_zero] at he3n; exact zero_ne_one he3n
  have h1 : u ∈ ({0}ᶜ : Set Space) := fun h => by
    rw [Set.mem_singleton_iff] at h; rw [h, norm_zero] at hun; exact zero_ne_one hun
  have hEq := hC h0 h1
  obtain ⟨q3, p3⟩ := qB_pB_radial hH he3n (hradH e3 he3r)
  obtain ⟨qu, pu⟩ := qB_pB_radial hH hun (hradH u hur)
  rw [p3, q3, pu, qu] at hEq
  set w₀ : ℝ := ((L : ℝ) + 1) * k with hw₀
  have hw0 : w₀ ≠ 0 := mul_ne_zero (by positivity) hk
  have e1 : ((L : ℝ) + 1) * eval e3 H = w₀ := by simp [hHdef, he3Z, hw₀]
  have e2 : ((L : ℝ) + 1) * eval u H = eval u (zonal L) * w₀ := by
    simp only [hHdef, map_mul, eval_C, hw₀]; ring
  rw [e1, e2] at hEq
  have hL4 : (2 * (L : ℝ) + 4) ≠ 0 := by positivity
  set s := -(3 * (L : ℝ) + 7) / -(2 * (L : ℝ) + 4) with hs
  have hs3 : 3 - 2 * s ≠ 0 := by
    rw [hs]
    have : (2 * (L : ℝ) + 4) ≠ 0 := hL4
    field_simp
    intro h
    rcases div_eq_zero_iff.mp h with h | h
    · linarith
    · exact this h
  have key : (eval u (zonal L) * w₀) ^ 3 * ((eval u (zonal L) * w₀) ^ 2) ^ (-s) =
      w₀ ^ 3 * (w₀ ^ 2) ^ (-s) := by
    apply mul_left_cancel₀ hL4
    linear_combination -hEq
  exact huZ (eq_one_of_rpow_eq hw0 hs3 key)

/-! ## `∇q × ∇p ≢ 0` for decaying exterior fields -/

/-- **`∇q × ∇p` does not vanish outside any ball** for a vacuum field on a region containing the
exterior of a ball, decaying as `O(‖x‖⁻³)`, not eventually zero, with `R(B) = 0` on `D`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.not_crossQP_far {D : Set Space}
    {B : Space → Space} (hB : VacuumField D B) {R C : ℝ} (hR : 0 < R)
    (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hrank : ∀ x ∈ D, rankForm B x = 0)
    (ρ₀ : ℝ) : ¬ ∀ x : Space, ρ₀ < ‖x‖ → crossQP B x = 0 := by
  intro hfar
  -- decay `O(‖x‖⁻²)` outside the ball of radius `R + 1`
  set R2 : ℝ := R + 1 with hR2
  have hR20 : 0 < R2 := by positivity
  have hext2 : {x : Space | R2 < ‖x‖} ⊆ D := fun x hx => hext (by
    have : R2 < ‖x‖ := hx
    change R < ‖x‖
    linarith)
  have hdec2 : ∀ x : Space, R2 < ‖x‖ → ‖B x‖ ≤ max C 0 * ‖x‖ ^ (-2 : ℝ) := by
    intro x hx
    have h1 : 1 ≤ ‖x‖ := by linarith
    calc ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ) := hdec x (by linarith)
      _ ≤ max C 0 * ‖x‖ ^ (-3 : ℝ) := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * ‖x‖ ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
          (le_max_right _ _)
  -- the leading multipole and its axis
  obtain ⟨p, l, ρ, H, e, hl, ⟨u, r, hu, huB⟩, hH, hΔ, hH0, he0, he, hlow, hall⟩ :=
    hB.leading_axisymmetric_of_rank hR20 hext2 hdec2 hne hrank
  -- no dipole
  have hp1 : ∀ y, p 1 (fun _ => y) = 0 := by
    refine diag_one_eq_zero_of_decay hu (hlow 0 (by omega)) (R := R2) (C := C) (fun x hx => ?_)
    have hx0 : 0 < ‖x‖ := hR20.trans hx
    rw [huB x hx]
    have h3 : ‖x‖ ^ (-3 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
      rw [Real.rpow_neg hx0.le]; norm_cast
    have h4 := hdec x (by linarith)
    rw [h3] at h4
    calc ‖B x‖ * ‖x‖ ^ 3 ≤ C * (‖x‖ ^ 3)⁻¹ * ‖x‖ ^ 3 := by gcongr
      _ = C := by field_simp
  obtain ⟨L, rfl⟩ : ∃ L, l = L + 1 := ⟨l - 1, by omega⟩
  have hL : 1 ≤ L := by
    by_contra hL0
    obtain rfl : L = 0 := by omega
    refine hH0 (NullCone.poly_eq_zero_of_eval (ρ := max ρ 0) fun x hx => ?_)
    have h1 := (hall x ((le_max_left _ _).trans_lt hx)).2.2
    rw [hp1, inner_zero_right] at h1
    have hx0 : 0 < ‖x‖ := (le_max_right _ _).trans_lt hx
    have : ‖x‖ ^ 2 ≠ 0 := by positivity
    exact ((mul_eq_zero.mp h1.symm).resolve_left this)
  simp only [Nat.add_sub_cancel] at hH
  -- the leading multipole inherits `∇q × ∇p = 0`
  obtain ⟨ρ1, -, hlead⟩ := leading_eq_zero_of_covariant covariant_crossQP hu hlow
    (ρ₀ := max ρ₀ R2) (fun x hx => by
      have hxR : R2 < ‖x‖ := (le_max_right _ _).trans_lt hx
      rw [crossQP_congr (B₂ := B) (Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hxR) fun y hy => huB y (by
          have : R2 < ‖y‖ := hy
          linarith))]
      exact hfar x ((le_max_left _ _).trans_lt hx))
  set H0 : Poly := MvPolynomial.C (-((L + 1 : ℕ) : ℝ)⁻¹) * H with hH0d
  have hM : ∀ x : Space, max ρ 0 < ‖x‖ → mpole p (L + 1) x = Bf L H0 x := fun x hx =>
    mpole_eq_Bf_lead (fun y hy => ⟨(hall y hy).2.1, (hall y hy).2.2⟩) hx
  have hlead0 : ∀ x : Space, max ρ1 (max ρ 0) < ‖x‖ → crossQP (Bf L H0) x = 0 := by
    intro x hx
    have hx1 : max ρ 0 < ‖x‖ := (le_max_right _ _).trans_lt hx
    rw [← crossQP_congr (B₁ := mpole p (L + 1)) (Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hx1) fun y hy => hM y hy)]
    exact hlead x ((le_max_left _ _).trans_lt hx)
  -- the frame
  obtain ⟨Q, hQ, hQ', t, hc, hQe⟩ := exists_frame he0
  set ρ0 := matIso Q hQ hQ' with hρ0
  have hρQ : ∀ y : Space, WithLp.ofLp (ρ0 y) = Q *ᵥ WithLp.ofLp y := fun y => rfl
  have hρc : ∀ a b, ρ0 (cross a b) = cross (ρ0 a) (ρ0 b) := matIso_cross hQ hQ' hc
  have hH0' : (lsub Q H0).IsHomogeneous L := by
    refine IsHomogeneous.lsub ?_ Q
    rw [hH0d]
    simpa using (isHomogeneous_C (Fin 3) (-((L + 1 : ℕ) : ℝ)⁻¹)).mul hH
  have lH0' : MvPolynomial.laplacian (lsub Q H0) = 0 := by
    rw [laplacian_lsub Q hQ', hH0d, C_mul', map_smul, hΔ, smul_zero, map_zero]
  have nH0' : lsub Q H0 ≠ 0 := by
    refine lsub_ne_zero hQ' ?_
    rw [hH0d]
    refine mul_ne_zero ?_ hH0
    rw [Ne, C_eq_zero]
    exact neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have rH0' : rotOp (MvPolynomial.map Complex.ofRealHom (lsub Q H0)) = 0 := by
    rw [hH0d]; exact rotOp_lead hc hQe he (-((L + 1 : ℕ) : ℝ)⁻¹)
  -- the rotated leading field is a multiple of the zonal multipole
  have hZ := eq_C_mul_zonal hH0' rH0' lH0'
  set k : ℝ := eval ![0, 0, 1] (lsub Q H0) with hk
  have hk0 : k ≠ 0 := fun h0 => nH0' (by rw [hZ, h0, MvPolynomial.C_0, zero_mul])
  refine crossQP_Bf_zonal_ne hL hk0 (max ρ1 (max ρ 0)) fun x hx => ?_
  have hconj : Bf L (MvPolynomial.C k * zonal L) = conjField ρ0 (Bf L H0) := by
    funext y
    rw [← hZ, conjField, conj_Bf ρ0 Q hρQ]
  rw [hconj, crossQP_conj hρc, hlead0 _ (by rwa [LinearIsometryEquiv.norm_map]), map_zero]

/-! ## Density -/

theorem analyticOnNhd_crossQP {s : Set Space} {B : Space → Space} (hB : AnalyticOnNhd ℝ B s) :
    AnalyticOnNhd ℝ (crossQP B) s := by
  have hq := analyticOnNhd_qB hB
  have hp : AnalyticOnNhd ℝ (pB B) s := analyticOnNhd_along hB hq
  exact analyticOnNhd_bilinear (s := s) crossBilinear (analyticOnNhd_gradient hq)
    (analyticOnNhd_gradient hp)

/-- **`∇q × ∇p ≠ 0` on an open dense subset of `D`** (paper, proof of Proposition [parallel]),
for a decaying exterior vacuum field, not eventually zero, with `R(B) = 0` on `D`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.crossQP_dense {D : Set Space} {B : Space → Space}
    (hB : VacuumField D B) (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R)
    (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hrank : ∀ x ∈ D, rankForm B x = 0) :
    IsOpen {x | x ∈ D ∧ crossQP B x ≠ 0} ∧ D ⊆ closure {x | x ∈ D ∧ crossQP B x ≠ 0} := by
  have han := analyticOnNhd_crossQP hB.analyticOnNhd
  refine ⟨han.continuousOn.isOpen_inter_preimage hB.isOpen isOpen_ne, fun x hx => ?_⟩
  rw [_root_.mem_closure_iff]
  intro O hO hxO
  by_contra hcon
  have hev : crossQP B =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem ((hO.inter hB.isOpen).mem_nhds ⟨hxO, hx⟩) fun y hy => by
      by_contra hy0
      exact hcon ⟨y, hy.1, hy.2, hy0⟩
  refine hB.not_crossQP_far hR hext hdec hne hrank R fun y hy => ?_
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hD hx hev (hext hy)

/-! ## The rotation field annihilates `q` and `p` -/

theorem inner_cross_self (a u : Space) : ⟪u, cross a u⟫ = 0 := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    cross_apply, Matrix.cons_val]
  ring

theorem hasFDerivAt_rotField (a c x : Space) :
    HasFDerivAt (fun y => cross a (y - c)) (crossCLM a) x := by
  change HasFDerivAt (fun y => crossCLM a (y - c)) (crossCLM a) x
  have h := (crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

/-- `K q = 0` where `[K, B] = 0`, for `K y = a × (y − c)`. -/
theorem along_rot_qB {B : Space → Space} {a c x : Space} (hB : DifferentiableAt ℝ B x)
    (hbr : VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0) :
    along (fun y => cross a (y - c)) (qB B) x = 0 := by
  have hq : HasFDerivAt (qB B) (2 • (innerSL ℝ (B x)).comp (fderiv ℝ B x)) x :=
    hB.hasFDerivAt.norm_sq
  rw [VectorField.lieBracket_eq] at hbr
  beta_reduce at hbr
  rw [(hasFDerivAt_rotField a c x).fderiv, sub_eq_zero] at hbr
  rw [along, hq.fderiv]
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
    Function.comp_apply, innerSL_apply_apply, nsmul_eq_mul]
  rw [hbr, crossCLM_apply, inner_cross_self, mul_zero]

/-- `K p = 0` where `[K, B] = 0` on an open set. -/
theorem along_rot_pB {B : Space → Space} {a c : Space} {U : Set Space} (hU : IsOpen U)
    (hBd : ∀ y ∈ U, DifferentiableAt ℝ B y)
    (hbr : ∀ y ∈ U, VectorField.lieBracket ℝ (fun y => cross a (y - c)) B y = 0)
    {x : Space} (hx : x ∈ U) (hq : ContDiffAt ℝ 2 (qB B) x) :
    along (fun y => cross a (y - c)) (pB B) x = 0 := by
  have hc := along_sub_along (V := fun y => cross a (y - c)) (W := B) hq
    (hasFDerivAt_rotField a c x).differentiableAt (hBd x hx)
  rw [hbr x hx, map_zero,
    along_along_eq_zero hU (fun y hy => along_rot_qB (hBd y hy) (hbr y hy)) hx, sub_zero] at hc
  exact hc

/-! ## Parallel vectors -/

/-- If `u × n = 0` and `n ≠ 0`, then `u = (u · n / ‖n‖²) n`. -/
theorem eq_smul_of_cross_eq_zero {u n : Space} (hc : cross u n = 0) (hn : n ≠ 0) :
    u = (⟪u, n⟫ / ‖n‖ ^ 2) • n := by
  have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hN : ‖n‖ ^ 2 = n 0 * n 0 + n 1 * n 1 + n 2 * n 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  have c0 := congrArg (fun v : Space => v 0) hc
  have c1 := congrArg (fun v : Space => v 1) hc
  have c2 := congrArg (fun v : Space => v 2) hc
  simp only [cross, PiLp.toLp_apply, cross_apply, Matrix.cons_val, PiLp.zero_apply] at c0 c1 c2
  have hi : ⟪u, n⟫ = n 0 * u 0 + n 1 * u 1 + n 2 * u 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hn2, hN, hi]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    linear_combination n 1 * c2 - n 2 * c1
  · simp only [Fin.mk_one, Fin.isValue]
    linear_combination n 2 * c0 - n 0 * c2
  · simp only [Fin.reduceFinMk, Fin.isValue]
    linear_combination n 0 * c1 - n 1 * c0

theorem cross_self' (n : Space) : cross n n = 0 := by
  ext i
  fin_cases i <;> simp [cross]

/-- If `u` and `v` are both orthogonal to `g` and `h` and `g × h ≠ 0`, then `u × v = 0`. -/
theorem cross_eq_zero_of_orth {u v g h : Space} (hn : cross g h ≠ 0) (hug : ⟪u, g⟫ = 0)
    (huh : ⟪u, h⟫ = 0) (hvg : ⟪v, g⟫ = 0) (hvh : ⟪v, h⟫ = 0) : cross u v = 0 := by
  rw [eq_smul_of_cross_eq_zero (cross_cross_eq_zero hug huh) hn,
    eq_smul_of_cross_eq_zero (cross_cross_eq_zero hvg hvh) hn, cross_smul_l, cross_smul_r,
    cross_self', smul_zero, smul_zero]

/-! ## The parallel theorem -/

/-- **Weak generators are parallel to the rotation field (paper, Proposition [parallel]), given
the pole test.** Under the hypotheses of the exterior rigidity theorem there are `c` and `a ≠ 0`
such that `K y = a × (y − c)` satisfies `[K, B] = 0` and `K · B = 0` on `D`, every weak generator
is parallel to `K` on `T` (`ξ × K = 0`), and `∇ψ ≠ 0` at every point of `T` where `B ≠ 0` and
`K ≠ 0` (that is, off the axis). -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.weakQS_parallel_of_poleTest (hP : PoleTest)
    {D T : Set Space} {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) :
    ∃ c a : Space, a ≠ 0 ∧
      (∀ x ∈ D, VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧
        ⟪cross a (x - c), B x⟫ = 0) ∧
      (∀ x ∈ T, cross (ξ x) (cross a (x - c)) = 0) ∧
      ∀ x ∈ T, B x ≠ 0 → cross a (x - c) ≠ 0 → ∇ ψ x ≠ 0 := by
  obtain ⟨c, a, ha, hsym⟩ := hB.exterior_rigidity_of_poleTest hP hD hR hext hdec hne hTD hT hx₀
    h hψ
  have hrank := hB.rankForm_eq_zero_of_weakQS hD hTD hT hx₀ h hψ
  obtain ⟨-, hdense⟩ := hB.crossQP_dense hD hR hext hdec hne hrank
  have hA := hB.analyticOnNhd
  have hBd : ∀ y ∈ D, DifferentiableAt ℝ B y := fun y hy => (hA y hy).differentiableAt
  have hq2 : ∀ y ∈ D, ContDiffAt ℝ 2 (qB B) y := fun y hy => (analyticOnNhd_qB hA y hy).contDiffAt
  have hbrT : ∀ z ∈ T, VectorField.lieBracket ℝ ξ B z = 0 := fun z hz =>
    h.lieBracket_eq_zero hT (fun y hy => hBd y (hTD hy)) (fun y hy => hB.div_eq_zero y (hTD hy))
      hψ hz
  -- on the dense set where `∇q × ∇p ≠ 0`
  have hgood : ∀ y ∈ T, crossQP B y ≠ 0 → cross (ξ y) (cross a (y - c)) = 0 := by
    intro y hy hy0
    have hξq : ⟪ξ y, ∇ (qB B) y⟫ = 0 := by
      rw [← along_eq_inner]; exact h.along_qB_eq_zero hy
    have hξp : ⟪ξ y, ∇ (pB B) y⟫ = 0 := by
      rw [← along_eq_inner]
      have hc := along_sub_along (f := qB B) (hq2 y (hTD hy)) (h.xi_diff y hy) (hBd y (hTD hy))
      rw [hbrT y hy, map_zero, along_along_eq_zero hT (fun z hz => h.along_qB_eq_zero hz) hy,
        sub_zero] at hc
      exact hc
    have hKq := along_rot_qB (hBd y (hTD hy)) (hsym y (hTD hy)).1
    have hKp := along_rot_pB hB.isOpen hBd (fun z hz => (hsym z hz).1) (hTD hy) (hq2 y (hTD hy))
    rw [along_eq_inner] at hKq hKp
    exact cross_eq_zero_of_orth hy0 hξq hξp hKq hKp
  -- by continuity on all of `T`
  have hpar : ∀ x ∈ T, cross (ξ x) (cross a (x - c)) = 0 := by
    intro x hx
    have hKc : Continuous fun y => cross a (y - c) :=
      (crossCLM a).continuous.comp (continuous_id.sub continuous_const)
    have hcont : ContinuousAt (fun y => cross (ξ y) (cross a (y - c))) x :=
      crossBilinear.continuous₂.continuousAt.comp
        ((h.xi_diff x hx).continuousAt.prodMk hKc.continuousAt)
    have hmem : x ∈ closure (T ∩ {y | y ∈ D ∧ crossQP B y ≠ 0}) :=
      hT.inter_closure ⟨hx, hdense (hTD hx)⟩
    have := isClosed_singleton.mem_of_frequently_of_tendsto
      ((mem_closure_iff_frequently.mp hmem).mono fun y hy => hgood y hy.1 hy.2.2) hcont
    exact this
  refine ⟨c, a, ha, hsym, hpar, fun x hx hBx hKx hgrad => ?_⟩
  -- `ξ = t K` with `t ≠ 0`, and `B × K ≠ 0`
  have hξ := eq_smul_of_cross_eq_zero (hpar x hx) hKx
  set t := ⟪ξ x, cross a (x - c)⟫ / ‖cross a (x - c)‖ ^ 2 with ht
  have ht0 : t ≠ 0 := fun h0 => h.xi_ne x hx (by rw [hξ, h0, zero_smul])
  have hBK : cross (B x) (cross a (x - c)) = 0 := by
    have h1 := h.cross_eq x hx
    rw [hgrad, neg_zero, hξ, cross_smul_r] at h1
    exact (smul_eq_zero.mp h1).resolve_left ht0
  have hB0 := eq_smul_of_cross_eq_zero hBK hKx
  rw [real_inner_comm, (hsym x (hTD hx)).2, zero_div, zero_smul] at hB0
  exact hBx hB0

end PlasmaLean.Fields.PoleJet
