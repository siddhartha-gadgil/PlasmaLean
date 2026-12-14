/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.NullConeBridge
public import PlasmaLean.Theory.Fields.LeadingPotential
public import TauCeti.Analysis.MvPolynomial.Laplacian
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The leading multipole on the null cone (note §11)

Part of Q-40 (N-219). Completes note §11.

* `diagPoly`, `eval_diagPoly`: the polynomial `Q = ⟪x, P(x, …, x)⟫` of the leading multilinear
  coefficient, homogeneous of degree `l + 1`.
* `laplacian_normPow_mul`: `Δ(‖x‖^(−k) Q) = ‖x‖^(−k−2) (S ΔQ + (k(k−1) − 2ke) Q)`.
* `normSq_mul_laplacian_diagPoly`, `diagPoly_eq`, `laplacian_leadPoly`: harmonicity of the leading
  potential gives `S ΔQ = 2(2l+1) Q`, so `Q = S H` with `H = ΔQ / (2(2l+1))` harmonic and
  homogeneous of degree `L = l − 1`; `leadPoly_ne_zero`: `H ≠ 0`.
* `rankForm_Bf_eq_zero`: `R(∇Φ₀) = 0` transfers to `B = ∇(‖x‖^(−(2L+1)) H)`.
* `VacuumField.leading_null_cone`: **§11.** For a decaying vacuum field, weakly quasisymmetric on
  an open set, the leading harmonic polynomial `H` has `Z = 0`.
* `cone_cross_eq_zero`: **(13) on the cone.** On the complex null cone `z · z = 0`, wherever
  `H(z) ≠ 0`, `z × Θ(z) = 0` with `Θ = L H ∇G − 2(L−1) G ∇H`.
* `poly_eq_zero_of_eval`: a polynomial vanishing outside a ball is zero (identity theorem).
-/

open Set Metric Filter Topology InnerProductSpace MvPolynomial
open scoped RealInnerProductSpace Gradient Laplacian

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.NullCone

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank Matrix

/-! ## Polynomials vanishing near infinity -/

/-- A polynomial vanishing outside a ball vanishes identically. -/
theorem poly_eq_zero_of_eval {F : Poly} {ρ : ℝ} (h : ∀ x : Space, ρ < ‖x‖ → eval x F = 0) :
    F = 0 := by
  have han : AnalyticOnNhd ℝ (fun x : Space => eval x F) univ :=
    AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap F
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Space, ρ < ‖x₀‖ := NormedSpace.exists_lt_norm ℝ Space ρ
  have hev : (fun x : Space => eval x F) =ᶠ[𝓝 x₀] 0 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx₀)
      fun x hx => h x hx
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ x₀) hev
  apply MvPolynomial.funext
  intro y
  have := hall (mem_univ (WithLp.toLp 2 y))
  simpa using this

/-! ## The polynomial of the leading potential -/

section Diag

variable {l : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin l => Space) Space)

/-- The polynomial `Q(x) = ⟪x, P(x, …, x)⟫`. -/
def diagPoly : Poly :=
  ∑ i : Fin 3, X i * ∑ f : Fin l → Fin 3,
    C (P (fun k => EuclideanSpace.single (f k) 1) i) * ∏ k, X (f k)

theorem eq_sum_single (x : Space) : x = ∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

theorem diag_apply (x : Space) (i : Fin 3) :
    P (fun _ => x) i =
      ∑ f : Fin l → Fin 3, (∏ k, x (f k)) * P (fun k => EuclideanSpace.single (f k) 1) i := by
  conv_lhs => rw [show (fun _ : Fin l => x) =
    fun _ => ∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ) from
      funext fun _ => eq_sum_single x]
  rw [P.map_sum]
  simp only [P.map_smul_univ, WithLp.ofLp_sum, Finset.sum_apply]
  simp [PiLp.smul_apply]

theorem eval_diagPoly (x : Space) : eval x (diagPoly P) = ⟪x, P (fun _ => x)⟫ := by
  simp only [diagPoly, map_sum, map_mul, eval_X, eval_C, map_prod, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem isHomogeneous_diagPoly : (diagPoly P).IsHomogeneous (l + 1) := by
  apply IsHomogeneous.sum
  intro i _
  rw [add_comm]
  apply (isHomogeneous_X ℝ i).mul
  apply IsHomogeneous.sum
  intro f _
  have h := (isHomogeneous_C (Fin 3) (P (fun k => EuclideanSpace.single (f k) 1) i)).mul
    (IsHomogeneous.prod Finset.univ (fun k => (X (f k) : Poly)) (fun _ => 1)
      fun k _ => isHomogeneous_X ℝ (f k))
  simpa using h

end Diag

/-! ## The Laplacian of `‖x‖^(−k) Q` -/

theorem contDiffAt_eval (Q : Poly) (x : Space) : ContDiffAt ℝ 2 (fun y : Space => eval y Q) x :=
  ((AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap Q) x (mem_univ x)).contDiffAt

theorem contDiffAt_normPow (k : ℝ) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : Space => ‖y‖ ^ k) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

/-- `Δ (‖x‖^(−k) Q) = ‖x‖^(−k−2) (S ΔQ + (k(k−1) − 2ke) Q)` for `Q` homogeneous of degree `e`. -/
theorem laplacian_normPow_mul {Q : Poly} {e : ℕ} (hQ : Q.IsHomogeneous e) (k : ℕ) {x : Space}
    (hx : x ≠ 0) :
    Δ (fun y : Space => ‖y‖ ^ (-(k : ℝ)) * eval y Q) x =
      ‖x‖ ^ (-(k : ℝ) - 2) * (eval x (Sp * MvPolynomial.laplacian Q) +
        ((k : ℝ) * (k - 1) - 2 * k * e) * eval x Q) := by
  rw [(contDiffAt_normPow _ hx).laplacian_fun_mul (contDiffAt_eval Q x), laplacian_eval_euclidean,
    TauCeti.laplacian_norm_rpow_of_ne _ hx, finrank_euclideanSpace_fin,
    Potential.gradient_norm_rpow hx, (hasGradientAt_eval Q x).gradient, real_inner_smul_left]
  have he : ⟪x, evv x (grad Q)⟫ = e * eval x Q := by
    calc ⟪x, evv x (grad Q)⟫ = ⟪evv x Xv, evv x (grad Q)⟫ := by rw [evv_Xv]
      _ = e * eval x Q := by
        rw [inner_evv, show Xv ⬝ᵥ grad Q = euler Q from rfl, euler_H hQ]; simp
  have hpow : ‖x‖ ^ (-(k : ℝ)) = ‖x‖ ^ (-(k : ℝ) - 2) * ‖x‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hx)]; norm_num
  rw [he, hpow, map_mul, eval_Sp]
  push_cast
  ring

theorem hasGradientAt_const_mul {f : Space → ℝ} {g x : Space} (c : ℝ) (h : HasGradientAt f g x) :
    HasGradientAt (fun z => c * f z) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  convert h.const_mul c using 1
  simp

/-! ## The harmonic polynomial of the leading potential -/

section Leading

variable {l : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin l => Space) Space)

theorem leadPot_eq_normPow (_hl : 1 ≤ l) (y : Space) :
    leadPot P y = -((l : ℝ)⁻¹) *
      (‖y‖ ^ (-((2 * l + 1 : ℕ) : ℝ)) * eval y (diagPoly P)) := by
  rw [leadPot_eq, eval_diagPoly, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  ring

/-- `S ΔQ = 2(2l+1) Q` for the polynomial `Q = ⟪x, P(x, …, x)⟫` of a harmonic leading
potential. -/
theorem normSq_mul_laplacian_diagPoly (hl : 1 ≤ l) {ρ : ℝ}
    (hh : ∀ x : Space, ρ < ‖x‖ → HarmonicAt (leadPot P) x) :
    Sp * MvPolynomial.laplacian (diagPoly P) = ((2 * (2 * l + 1) : ℕ) : Poly) * diagPoly P := by
  rw [← sub_eq_zero]
  refine poly_eq_zero_of_eval (ρ := max ρ 0) fun x hx => ?_
  have hxρ : ρ < ‖x‖ := (le_max_left _ _).trans_lt hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((le_max_right _ _).trans_lt hx)
  have hΔ : Δ (leadPot P) x = 0 := (hh x hxρ).2.self_of_nhds
  have hfun : leadPot P = (-((l : ℝ)⁻¹)) •
      fun y : Space => ‖y‖ ^ (-((2 * l + 1 : ℕ) : ℝ)) * eval y (diagPoly P) := by
    funext y; rw [leadPot_eq_normPow P hl]; rfl
  rw [hfun, laplacian_smul _ ((contDiffAt_normPow _ hx0).mul (contDiffAt_eval _ x)),
    laplacian_normPow_mul (isHomogeneous_diagPoly P) _ hx0, smul_eq_mul] at hΔ
  have hl0 : ((l : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : l ≠ 0))
  have hp : ‖x‖ ^ (-((2 * l + 1 : ℕ) : ℝ) - 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) _).ne'
  have h2 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hΔ).resolve_left (neg_ne_zero.mpr hl0))).resolve_left hp
  simp only [map_sub, map_mul, map_natCast] at h2 ⊢
  push_cast at h2 ⊢
  linear_combination h2

/-- The harmonic polynomial `H = ΔQ / (2(2l+1))` with `Q = S H`. -/
def leadPoly : Poly := C (1 / (2 * (2 * l + 1) : ℝ)) * MvPolynomial.laplacian (diagPoly P)

theorem isHomogeneous_leadPoly : (leadPoly P).IsHomogeneous (l - 1) := by
  have h := (isHomogeneous_C (Fin 3) (1 / (2 * (2 * l + 1) : ℝ))).mul
    (isHomogeneous_diagPoly P).laplacian
  simpa [leadPoly] using h

variable {P}

theorem diagPoly_eq (hl : 1 ≤ l) {ρ : ℝ} (hh : ∀ x : Space, ρ < ‖x‖ → HarmonicAt (leadPot P) x) :
    diagPoly P = Sp * leadPoly P := by
  have h := normSq_mul_laplacian_diagPoly P hl hh
  have hc : (C (1 / (2 * (2 * l + 1) : ℝ)) : Poly) * ((2 * (2 * l + 1) : ℕ) : Poly) = 1 := by
    rw [← map_natCast C, ← C_mul]; push_cast; field_simp; simp
  rw [leadPoly, ← mul_assoc, mul_comm Sp, mul_assoc, h, ← mul_assoc, hc, one_mul]

theorem laplacian_leadPoly (hl : 1 ≤ l) {ρ : ℝ}
    (hh : ∀ x : Space, ρ < ‖x‖ → HarmonicAt (leadPot P) x) :
    MvPolynomial.laplacian (leadPoly P) = 0 := by
  have h := normSq_mul_laplacian_diagPoly P hl hh
  rw [diagPoly_eq hl hh, Sp, laplacian_normSq_mul (isHomogeneous_leadPoly P)] at h
  have h2 : normSq (Fin 3) ℝ * (normSq (Fin 3) ℝ * MvPolynomial.laplacian (leadPoly P)) = 0 := by
    have hcard : (2 * Fintype.card (Fin 3) + 4 * (l - 1)) = 2 * (2 * l + 1) := by simp; omega
    rw [hcard, nsmul_eq_mul] at h
    linear_combination h
  have hS : (normSq (Fin 3) ℝ : Poly) ≠ 0 := normSq_ne_zero (Fin 3) ℝ
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hS)).resolve_left hS

theorem leadPot_eq_leadPoly (hl : 1 ≤ l) {ρ : ℝ}
    (hh : ∀ x : Space, ρ < ‖x‖ → HarmonicAt (leadPot P) x) {y : Space} (hy : y ≠ 0) :
    leadPot P y = -((l : ℝ)⁻¹) *
      (‖y‖ ^ (-((2 * (l - 1) + 1 : ℕ) : ℝ)) * eval y (leadPoly P)) := by
  rw [leadPot_eq_normPow P hl, diagPoly_eq hl hh, map_mul, eval_Sp, norm_sq_eq_rpow]
  have h : ‖y‖ ^ (-((2 * l + 1 : ℕ) : ℝ)) * ‖y‖ ^ (2 : ℝ) =
      ‖y‖ ^ (-((2 * (l - 1) + 1 : ℕ) : ℝ)) := by
    rw [rpow_mul_rpow_norm hy]
    congr 1
    push_cast [Nat.cast_sub hl]
    ring
  rw [← h]
  ring

theorem gradient_leadPot_eq (hl : 1 ≤ l) {ρ : ℝ}
    (hh : ∀ x : Space, ρ < ‖x‖ → HarmonicAt (leadPot P) x) {z : Space} (hz : z ≠ 0) :
    ∇ (leadPot P) z = (-((l : ℝ)⁻¹)) • Bf (l - 1) (leadPoly P) z := by
  set g : Space → ℝ := fun w => ‖w‖ ^ (-((2 * (l - 1) + 1 : ℕ) : ℝ)) * eval w (leadPoly P)
  have hev : leadPot P =ᶠ[𝓝 z] fun w => -((l : ℝ)⁻¹) * g w :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => leadPot_eq_leadPoly hl hh hw
  have hg : HasGradientAt g (∇ g z) z :=
    ((contDiffAt_normPow _ hz).mul (contDiffAt_eval _ z)).differentiableAt
      (by norm_num) |>.hasGradientAt
  rw [((hasGradientAt_const_mul _ hg).congr_of_eventuallyEq hev).gradient, gradient_pot _ _ hz]

theorem rankForm_Bf_eq_zero (hl : 1 ≤ l) {ρ : ℝ}
    (hh : ∀ x : Space, ρ < ‖x‖ → HarmonicAt (leadPot P) x)
    (hR : ∀ x : Space, ρ < ‖x‖ → rankForm (∇ (leadPot P)) x = 0) {x : Space}
    (hx : max ρ 0 < ‖x‖) : rankForm (Bf (l - 1) (leadPoly P)) x = 0 := by
  have hxρ : ρ < ‖x‖ := (le_max_left _ _).trans_lt hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((le_max_right _ _).trans_lt hx)
  have hc : (-((l : ℝ)⁻¹)) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by exact_mod_cast (by omega)))
  have hev : ∇ (leadPot P) =ᶠ[𝓝 x]
      fun z => (-((l : ℝ)⁻¹)) • Bf (l - 1) (leadPoly P) ((1 : ℝ) • z) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx0) fun z hz => by
      change ∇ (leadPot P) z = (-((l : ℝ)⁻¹)) • Bf (l - 1) (leadPoly P) ((1 : ℝ) • z)
      rw [one_smul]; exact gradient_leadPot_eq hl hh hz
  have h := hR x hxρ
  rw [rankForm_congr hev, rankForm_smul_comp_smul hc one_ne_zero, one_smul] at h
  have hc9 : (-((l : ℝ)⁻¹)) ^ 9 * (1 : ℝ) ^ 6 ≠ 0 := by simp [hc]
  exact (mul_eq_zero.mp h).resolve_left hc9

theorem leadPoly_ne_zero (hl : 1 ≤ l) {ρ : ℝ}
    (hh : ∀ x : Space, ρ < ‖x‖ → HarmonicAt (leadPot P) x)
    (hg : ∀ x : Space, ρ < ‖x‖ → ∇ (leadPot P) x = multipole P x)
    (hP : ∃ y, P (fun _ => y) ≠ 0) : leadPoly P ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ := hP
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hy
    have := map_smul_diag P 0 0
    simp only [zero_smul] at this
    rw [this, zero_pow (by omega), zero_smul]
  -- a point `x` far out with `inv x = t y`
  set ρ' := max ρ 1
  set t : ℝ := (ρ' * ‖y‖ + 1)⁻¹ with ht
  have hρ'0 : 0 < ρ' := lt_max_of_lt_right one_pos
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have ht0 : 0 < t := inv_pos.mpr (by positivity)
  set x := Potential.inv (t • y)
  have hty : t • y ≠ 0 := smul_ne_zero ht0.ne' hy0
  have hxn : ‖x‖ = (t * ‖y‖)⁻¹ := by
    rw [Potential.norm_inv, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hxρ : ρ < ‖x‖ := by
    rw [hxn, mul_inv, ht, inv_inv]
    have : ρ' < (ρ' * ‖y‖ + 1) * ‖y‖⁻¹ := by
      rw [add_mul, mul_assoc, mul_inv_cancel₀ hny.ne', mul_one]
      linarith [inv_pos.mpr hny]
    exact (le_max_left _ _).trans_lt this
  have hx0 : x ≠ 0 := Potential.inv_apply_ne_zero hty
  have hzero : ∇ (leadPot P) x = 0 := by
    have hV : evv x (Vp (l - 1) 0) = 0 := by ext i; simp [grad]
    rw [gradient_leadPot_eq hl hh hx0, Bf, h0, hV, smul_zero, smul_zero]
  rw [hg x hxρ, multipole, Potential.inv_inv_eq, map_smul_diag] at hzero
  have hn : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx0)
  rcases smul_eq_zero.mp hzero with h | h
  · exact hn h
  · rcases smul_eq_zero.mp h with h' | h'
    · exact (pow_ne_zero _ ht0.ne') h'
    · exact hy h'

end Leading

/-! ## Note §11 -/

/-- The same, with the rank identity `R(B) = 0` on `D` as hypothesis in place of weak
quasisymmetry. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.leading_null_cone_of_rank {D : Set Space}
    {B : Space → Space} (hB : PlasmaLean.Vacuum.VacuumField D B) {R C : ℝ} (hR : 0 < R)
    (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-2 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hrank : ∀ x ∈ D, rankForm B x = 0) :
    ∃ (p : FormalMultilinearSeries ℝ Space Space) (l : ℕ) (ρ : ℝ) (H : Poly), 1 ≤ l ∧
      (∃ (u : Space → Space) (r : ENNReal), HasFPowerSeriesOnBall u p 0 r ∧
        ∀ x : Space, R < ‖x‖ → ‖x‖⁻¹ • u (Potential.inv x) = B x) ∧
      H.IsHomogeneous (l - 1) ∧ MvPolynomial.laplacian H = 0 ∧ H ≠ 0 ∧ Zp (l - 1) H = 0 ∧
      (∀ k < l, ∀ y, p k (fun _ => y) = 0) ∧ ∀ x : Space, ρ < ‖x‖ →
        HasSum (fun k => ‖x‖⁻¹ • p k (fun _ => Potential.inv x)) (B x) ∧
        ∇ (leadPot (p l)) x = multipole (p l) x ∧
        ⟪x, p l (fun _ => x)⟫ = ‖x‖ ^ 2 * eval x H := by
  obtain ⟨p, l, ρ, hl1, hu, hpl, hlow, hall⟩ :=
    hB.leading_potential_of_rank hR hext hdec hne hrank
  have hh : ∀ x : Space, ρ < ‖x‖ → HarmonicAt (leadPot (p l)) x := fun x hx => (hall x hx).2.1
  have hg : ∀ x : Space, ρ < ‖x‖ → ∇ (leadPot (p l)) x = multipole (p l) x :=
    fun x hx => (hall x hx).2.2.1
  have hrk : ∀ x : Space, ρ < ‖x‖ → rankForm (∇ (leadPot (p l))) x = 0 :=
    fun x hx => (hall x hx).2.2.2.1
  refine ⟨p, l, ρ, leadPoly (p l), hl1, hu, isHomogeneous_leadPoly _, laplacian_leadPoly hl1 hh,
    leadPoly_ne_zero hl1 hh hg hpl, ?_, hlow, fun x hx => ⟨(hall x hx).1, hg x hx, ?_⟩⟩
  · funext i
    refine poly_eq_zero_of_eval (ρ := max ρ 0) fun x hx => ?_
    have hx0 : x ≠ 0 := norm_pos_iff.mp ((le_max_right _ _).trans_lt hx)
    exact eval_Zp_eq_zero (isHomogeneous_leadPoly _) hx0 (rankForm_Bf_eq_zero hl1 hh hrk hx) i
  · rw [← eval_diagPoly, diagPoly_eq hl1 hh, map_mul, eval_Sp]

/-- **Note §11, the leading multipole on the null cone.** Under the hypotheses of §10, the
leading potential is `Φ₀ = −l⁻¹ H ‖x‖^(−(2L+1))` for a nonzero harmonic polynomial `H`,
homogeneous of degree `L = l − 1`, with `⟪x, p_l(x, …, x)⟫ = ‖x‖² H(x)`, and the polynomial
vector `Z = c₀ H¹¹ (x × Θ) + S R` of (13) vanishes identically. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.leading_null_cone {D T : Set Space}
    {B ξ : Space → Space} {ψ : Space → ℝ} (hB : PlasmaLean.Vacuum.VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-2 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) :
    ∃ (p : FormalMultilinearSeries ℝ Space Space) (l : ℕ) (ρ : ℝ) (H : Poly), 1 ≤ l ∧
      (∃ (u : Space → Space) (r : ENNReal), HasFPowerSeriesOnBall u p 0 r ∧
        ∀ x : Space, R < ‖x‖ → ‖x‖⁻¹ • u (Potential.inv x) = B x) ∧
      H.IsHomogeneous (l - 1) ∧ MvPolynomial.laplacian H = 0 ∧ H ≠ 0 ∧ Zp (l - 1) H = 0 ∧
      (∀ k < l, ∀ y, p k (fun _ => y) = 0) ∧ ∀ x : Space, ρ < ‖x‖ →
        HasSum (fun k => ‖x‖⁻¹ • p k (fun _ => Potential.inv x)) (B x) ∧
        ∇ (leadPot (p l)) x = multipole (p l) x ∧
        ⟪x, p l (fun _ => x)⟫ = ‖x‖ ^ 2 * eval x H :=
  hB.leading_null_cone_of_rank hR hext hdec hne
    (hB.rankForm_eq_zero_of_weakQS hD hTD hT hx₀ h hψ)

/-- `c₀ ≠ 0` over `ℂ`. -/
theorem c0_ne_zero (L : ℕ) : c0 (L : ℂ) ≠ 0 := by
  have h1 : ((2 * L + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((3 * L + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3 : ((4 * L + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at h1 h2 h3
  unfold c0
  simp [h1, h2, h3]

/-- **Equation (13) on the complex null cone.** If `Z = 0`, then at every point `z` of the
complex null cone `z · z = 0` with `H(z) ≠ 0`, `z × Θ(z) = 0`. -/
theorem cone_cross_eq_zero {L : ℕ} {H : Poly} (hZ : Zp L H = 0) {z : Fin 3 → ℂ}
    (hz : ∑ i, z i ^ 2 = 0) (hHz : aeval z H ≠ 0) (i : Fin 3) :
    aeval z ((Xv ⨯₃ Theta L H) i) = 0 := by
  have h := congrArg (aeval z) (congrFun hZ i)
  have hS : aeval z Sp = 0 := by
    rw [Sp, normSq_def]; simpa using hz
  simp only [Zp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, hS, zero_mul,
    add_zero, Pi.zero_apply, map_zero, map_pow] at h
  have hc : aeval z (c0 (L : Poly)) = c0 (L : ℂ) := by simp [c0]
  rw [hc] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (c0_ne_zero L) (pow_ne_zero _ hHz))

end PlasmaLean.Fields.NullCone
