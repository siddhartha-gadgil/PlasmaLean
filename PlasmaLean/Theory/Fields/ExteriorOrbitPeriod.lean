/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.EmbeddedMagneticTorus

/-!
# Every field line on a magnetic torus closes (Theorem 1.2, first part)

Let `B` be a vacuum field on `D` with a rotation symmetry `K x = a × (x − c)`, `a ≠ 0`:
`[K, B] = 0` and `K · B = 0` on `D` (`RotationSymmetry`). Let `T = F(ℝ²)` be a magnetic torus
of `B` in `D` (`MagneticTorus`). Then (`closed_orbits_of_rotation`):

* there is `A > 0` such that every line of `X = B/|B|²` on `T` returns to its starting point
  exactly at the times `n A`, `n ∈ ℤ` (`xLine_return_iff`), and in the parameter plane the
  displacement over one period is a single nonzero lattice vector `k` for all lines
  (`orbit_class`);
* every field line of `B` on `T` is periodic with a positive period (`bLine_periodic`).

The proof is the argument of the implementation brief (N-221), carried out on the parameter
plane, where the closed forms `β = B♭` and `η = (B × K)♭` have global primitives `U` and `H`:

1. `T` misses the axis (`rot_ne_zero`): along a line, `κ = K(γ)` satisfies `κ' = DB(κ)/|B|²`,
   so `K` vanishing once vanishes along the line, which then runs along the axis at speed
   bounded below, contradicting compactness;
2. each line stays in the plane through the axis containing it (`plane_invariant`), by
   `K · B = 0` and Grönwall;
3. at a maximum of the height `⟪a, x⟫` on `T`, the form `η` vanishes on `T`; `η = 0` is
   propagated along the line since `H` is conserved and the flow is Lipschitz
   (`etaT_flow_eq_zero`), and passes to a limit point `y`. There `U` and the angle about the
   axis are local coordinates, and two visits of the line near `y` in the same plane are joined
   by a short arc: the line returns (`exists_return`);
4. the set of points returning after time `s` is open: near a point where `η ≠ 0` the
   conserved pair `(U, H)` is a local coordinate system, and elsewhere `(U, angle)` is
   (`isOpen_fix`). `TorusFlow.common_period` then gives the common period.

No global primitive in space, rotation invariance of `D`, Sard's theorem, or Jordan curve
theorem is used.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.MagTorus

open PlasmaLean.Vacuum PlasmaLean.Fields PlasmaLean.Fields.PoleJet PlasmaLean.Fields.TorusFlow
open PlasmaLean.Forms

/-- **A rotation symmetry** of a vacuum field: `[K, B] = 0` and `K · B = 0` on `D` for
`K x = a × (x − c)`, `a ≠ 0`. -/
structure RotationSymmetry (D : Set Space) (B : Space → Space) (a c : Space) : Prop where
  vac : VacuumField D B
  ne : a ≠ 0
  bracket : ∀ x ∈ D, VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0
  orth : ∀ x ∈ D, ⟪cross a (x - c), B x⟫ = 0

/-! ## Vector identities used below -/

theorem plane_identity (a b n r : Space) :
    ⟪b, n⟫ * ⟪cross a r, cross a r⟫ = ⟪cross a b, cross a r⟫ * ⟪r, n⟫ +
      (⟪r, r⟫ * ⟪b, a⟫ - ⟪r, a⟫ * ⟪b, r⟫) * ⟪a, n⟫ + ⟪n, cross a r⟫ * ⟪b, cross a r⟫ := by
  simp only [inner_coords, (cross_coords a b).1, (cross_coords a b).2.1, (cross_coords a b).2.2,
    (cross_coords a r).1, (cross_coords a r).2.1, (cross_coords a r).2.2]
  ring

theorem angle_identity (a r₀ r z : Space) :
    ⟪r, cross (cross a r₀) a⟫ * ⟪z, cross a r₀⟫ - ⟪r, cross a r₀⟫ * ⟪z, cross (cross a r₀) a⟫ =
      ⟪cross a r₀, cross a r₀⟫ * ⟪z, cross a r⟫ := by
  simp only [inner_coords, (cross_coords a r₀).1, (cross_coords a r₀).2.1,
    (cross_coords a r₀).2.2, (cross_coords (cross a r₀) a).1, (cross_coords (cross a r₀) a).2.1,
    (cross_coords (cross a r₀) a).2.2, (cross_coords a r).1, (cross_coords a r).2.1,
    (cross_coords a r).2.2]
  ring

theorem inner_m_self (a r₀ : Space) : ⟪r₀, cross (cross a r₀) a⟫ = ⟪cross a r₀, cross a r₀⟫ := by
  simp only [inner_coords, (cross_coords a r₀).1, (cross_coords a r₀).2.1,
    (cross_coords a r₀).2.2, (cross_coords (cross a r₀) a).1, (cross_coords (cross a r₀) a).2.1,
    (cross_coords (cross a r₀) a).2.2]
  ring

theorem inner_self_rot (a r : Space) : ⟪r, cross a r⟫ = 0 := inner_cross_right_self a r

/-- A Grönwall contradiction: a bounded function cannot have derivative bounded below by a
positive constant. -/
theorem false_of_deriv_ge {h d : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (d t) t) {m : ℝ} (hm : 0 < m)
    (hge : ∀ t, m ≤ d t) {M : ℝ} (hb : ∀ t, |h t| ≤ M) : False := by
  have hD : ∀ t, HasDerivAt (fun t => h t - m * t) (d t - m) t := fun t => by
    convert (hd t).sub ((hasDerivAt_id' t).const_mul m) using 1; ring
  have hmono : Monotone fun t => h t - m * t :=
    monotone_of_deriv_nonneg (fun t => (hD t).differentiableAt) fun t => by
      rw [(hD t).deriv]; linarith [hge t]
  set t := (2 * M + 1) / m
  have h1 := hmono (show (0 : ℝ) ≤ t by
    have : 0 ≤ M := (abs_nonneg _).trans (hb 0)
    positivity)
  simp only [mul_zero, sub_zero] at h1
  have ht : m * t = 2 * M + 1 := by simp only [t]; field_simp
  have := hb 0
  have := hb t
  rw [abs_le] at *
  linarith

/-! ## Two-dimensional linear algebra -/

/-- If `β W = 1`, `η W = 0` and `η ≠ 0` on the plane, then `(β, η)` is injective. -/
theorem inj_two_forms {β η : P →L[ℝ] ℝ} {W : P} (hβ : β W = 1) (hη : η W = 0) (hη0 : η ≠ 0) :
    Function.Injective (β.prod η) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
  have e : ∀ (f : P →L[ℝ] ℝ) (u : P), f u = u.1 * f (1, 0) + u.2 * f (0, 1) := fun f u => by
    calc f u = f (u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ))) := by
          congr 1; ext <;> simp
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 := e β W
  have h2 := e η W
  have h3 := e β v
  have h4 := e η v
  rw [hβ] at h1; rw [hη] at h2; rw [hv.1] at h3; rw [hv.2] at h4
  have hdet : v.1 * W.2 - v.2 * W.1 = 0 := by
    by_contra hne
    apply hη0
    ext
    · have : η (1, 0) * (v.1 * W.2 - v.2 * W.1) = 0 := by
        linear_combination -W.2 * h4 + v.2 * h2
      simpa using (mul_eq_zero.mp this).resolve_right hne
    · have : η (0, 1) * (v.1 * W.2 - v.2 * W.1) = 0 := by
        linear_combination W.1 * h4 - v.1 * h2
      simpa using (mul_eq_zero.mp this).resolve_right hne
  have hv1 : v.1 = 0 := by linear_combination v.1 * h1 - W.1 * h3 + β (0, 1) * hdet
  have hv2 : v.2 = 0 := by linear_combination v.2 * h1 - W.2 * h3 - β (1, 0) * hdet
  ext <;> simp [hv1, hv2]

/-- A map with injective strict derivative on the plane is injective near the point. -/
theorem exists_injOn {Λ : P → P} {L : P →L[ℝ] P} {p₀ : P} (hΛ : HasStrictFDerivAt Λ L p₀)
    (hL : Function.Injective L) : ∃ N ∈ 𝓝 p₀, InjOn Λ N := by
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : P →ₗ[ℝ] P))).mp hL
  set e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL)
    (LinearMap.range_eq_top.mpr hsurj)
  have he : (e : P →L[ℝ] P) = L := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hΛ' : HasStrictFDerivAt Λ (e : P →L[ℝ] P) p₀ := he ▸ hΛ
  refine ⟨_, hΛ'.eventually_left_inverse, fun x hx y hy hxy => ?_⟩
  have hx' : hΛ'.localInverse Λ e p₀ (Λ x) = x := hx
  have hy' : hΛ'.localInverse Λ e p₀ (Λ y) = y := hy
  rw [← hx', ← hy', hxy]

/-! ## The flow on the torus -/

variable {D : Set Space} {B : Space → Space} {F : P → Space} {a c : Space}

namespace MagneticTorus

variable (hT : MagneticTorus D B F) (hR : RotationSymmetry D B a c) (hV : PField (wX B F))
include hT

theorem hasDerivAt_line (p : P) (t : ℝ) :
    HasDerivAt (fun s => F (flow hV s p)) (fieldX B (F (flow hV t p))) t := by
  have h := ((hT.contDiff.differentiable (by norm_num)) (flow hV t p)).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_flow hV p t)
  rwa [hT.fderiv_wX] at h

theorem continuous_line (p : P) : Continuous fun s => F (flow hV s p) :=
  hT.continuous.comp (continuous_flow_time hV p)

theorem exists_bound_F : ∃ M, ∀ p, ‖F p‖ ≤ M :=
  hT.periodic.exists_bound hT.continuous

theorem exists_bound_B (hB : VacuumField D B) : ∃ M, 0 < M ∧ ∀ p, ‖B (F p)‖ ≤ M := by
  obtain ⟨M, hM⟩ := hT.compB_periodic.exists_bound (hT.compB_contDiff hB).continuous
  exact ⟨M, (norm_pos_iff.mpr (hT.ne_zero 0)).trans_le (hM 0), hM⟩

include hR

omit hT in
theorem hasFDerivAt_B {z : Space} (hz : z ∈ D) : HasFDerivAt B (fderiv ℝ B z) z :=
  ((hR.vac.contDiffOn.contDiffAt (hR.vac.isOpen.mem_nhds hz)).differentiableAt
    (by norm_num)).hasFDerivAt

theorem continuous_fderiv_line (p : P) :
    Continuous fun t => fderiv ℝ B (F (flow hV t p)) :=
  (hR.vac.contDiffOn.continuousOn_fderiv_of_isOpen hR.vac.isOpen (by norm_num)).comp_continuous
    (hT.continuous_line hV p) fun _ => hT.mem _

theorem continuous_inv_normsq (p : P) :
    Continuous fun t => (‖B (F (flow hV t p))‖ ^ 2)⁻¹ :=
  (((hT.compB_contDiff hR.vac).continuous.comp (continuous_flow_time hV p)).norm.pow 2).inv₀
    fun _ => (hT.norm_sq_pos _).ne'

/-- **The torus misses the axis** (step 1). -/
theorem rot_ne_zero (p : P) : cross a (F p - c) ≠ 0 := by
  intro h0
  have hV : PField (wX B F) := hT.pField hR.vac
  set γ : ℝ → Space := fun s => F (flow hV s p)
  have hγ := hT.hasDerivAt_line hV p
  have hmem : ∀ t, γ t ∈ D := fun t => hT.mem _
  set κ : ℝ → Space := fun s => cross a (γ s - c)
  have hκ : ∀ t, HasDerivAt κ (cross a (fieldX B (γ t))) t := fun t => by
    have := (hasFDerivAt_rotK a c (γ t)).comp_hasDerivAt t (hγ t)
    rw [crossCLM_apply] at this
    exact this
  have hκ' : ∀ t, cross a (fieldX B (γ t)) =
      (‖B (γ t)‖ ^ 2)⁻¹ • fderiv ℝ B (γ t) (κ t) := fun t => by
    rw [fderiv_rotK_of_bracket (hR.bracket _ (hmem t)), fieldX, ← crossBilinear_apply,
      map_smul]; rfl
  set L : ℝ → ℝ := fun t => 2 * ((‖B (γ t)‖ ^ 2)⁻¹ * ‖fderiv ℝ B (γ t)‖)
  have hL : Continuous L :=
    continuous_const.mul ((hT.continuous_inv_normsq hR hV p).mul
      (hT.continuous_fderiv_line hR hV p).norm)
  have hf : ∀ t, HasDerivAt (fun s => ⟪κ s, κ s⟫)
      (⟪κ t, cross a (fieldX B (γ t))⟫ + ⟪cross a (fieldX B (γ t)), κ t⟫) t :=
    fun t => (hκ t).inner ℝ (hκ t)
  have hbound : ∀ t, |⟪κ t, cross a (fieldX B (γ t))⟫ + ⟪cross a (fieldX B (γ t)), κ t⟫| ≤
      L t * |⟪κ t, κ t⟫| := fun t => by
    have e1 : ⟪κ t, cross a (fieldX B (γ t))⟫ + ⟪cross a (fieldX B (γ t)), κ t⟫ =
        2 * ⟪κ t, cross a (fieldX B (γ t))⟫ := by
      rw [real_inner_comm (κ t) (cross a (fieldX B (γ t)))]; ring
    rw [e1, hκ' t, abs_mul, abs_two, real_inner_self_eq_norm_sq,
      abs_of_nonneg (sq_nonneg ‖κ t‖)]
    have h1 := abs_real_inner_le_norm (κ t) ((‖B (γ t)‖ ^ 2)⁻¹ • fderiv ℝ B (γ t) (κ t))
    have h2 : ‖(‖B (γ t)‖ ^ 2)⁻¹ • fderiv ℝ B (γ t) (κ t)‖ ≤
        (‖B (γ t)‖ ^ 2)⁻¹ * (‖fderiv ℝ B (γ t)‖ * ‖κ t‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (fderiv ℝ B (γ t)).le_opNorm _
    calc 2 * |⟪κ t, (‖B (γ t)‖ ^ 2)⁻¹ • fderiv ℝ B (γ t) (κ t)⟫|
        ≤ 2 * (‖κ t‖ * ((‖B (γ t)‖ ^ 2)⁻¹ * (‖fderiv ℝ B (γ t)‖ * ‖κ t‖))) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = L t * ‖κ t‖ ^ 2 := by simp only [L]; ring
  have hκ0 : ∀ t, κ t = 0 := fun t => by
    have := eq_zero_of_abs_deriv_le hf hL hbound (t₀ := 0) (by simp [κ, γ, h0]) t
    exact inner_self_eq_zero.mp this
  -- the line runs along the axis
  have hpar : ∀ t, cross a (B (γ t)) = 0 := fun t => by
    rw [← fderiv_rotK_of_bracket (hR.bracket _ (hmem t))]
    change fderiv ℝ B (γ t) (κ t) = 0
    rw [hκ0 t, map_zero]
  obtain ⟨MB, hMB0, hMB⟩ := hT.exists_bound_B hR.vac
  obtain ⟨MF, hMF⟩ := hT.exists_bound_F
  set d : ℝ → ℝ := fun t => (‖B (γ t)‖ ^ 2)⁻¹ * ⟪a, B (γ t)⟫
  have hh : ∀ t, HasDerivAt (fun s => ⟪a, γ s⟫) (d t) t := fun t => by
    have := (hasDerivAt_const t a).inner ℝ (hγ t)
    simpa [fieldX, inner_smul_right, d] using this
  have hdc : Continuous d := (hT.continuous_inv_normsq hR hV p).mul
    (continuous_const.inner ((hT.compB_contDiff hR.vac).continuous.comp
      (continuous_flow_time hV p)))
  set m := ‖a‖ / MB
  have hm : 0 < m := div_pos (norm_pos_iff.mpr hR.ne) hMB0
  have hd2 : ∀ t, m ^ 2 ≤ d t ^ 2 := fun t => by
    have hB0 : 0 < ‖B (γ t)‖ := norm_pos_iff.mpr (hT.ne_zero _)
    have hlag : ⟪a, B (γ t)⟫ ^ 2 = ‖a‖ ^ 2 * ‖B (γ t)‖ ^ 2 := by
      have := norm_cross_sq a (B (γ t))
      rw [hpar t, inner_zero_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        at this
      linarith
    have hle : ‖B (γ t)‖ ≤ MB := hMB _
    have hdsq : d t ^ 2 = ‖a‖ ^ 2 / ‖B (γ t)‖ ^ 2 := by
      simp only [d]
      rw [mul_pow, hlag]
      field_simp
    rw [hdsq, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hB0 2) (pow_le_pow_left₀ hB0.le hle 2)
  have hd0 : ∀ t, d t ≠ 0 := fun t h => by
    have := hd2 t; rw [h] at this; nlinarith
  have hsign : (∀ t, 0 < d t) ∨ ∀ t, d t < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hcon
    have ht₁' : d t₁ < 0 := lt_of_le_of_ne ht₁ (hd0 t₁)
    have ht₂' : 0 < d t₂ := lt_of_le_of_ne ht₂ (hd0 t₂).symm
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := t₁) (b := t₂) hdc.continuousOn
      (show (0 : ℝ) ∈ uIcc (d t₁) (d t₂) from Set.mem_uIcc.mpr (Or.inl ⟨ht₁'.le, ht₂'.le⟩))
    exact hd0 t ht
  have hhb : ∀ t, |⟪a, γ t⟫| ≤ ‖a‖ * MF := fun t =>
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact hMF _)
  rcases hsign with hpos | hneg
  · refine false_of_deriv_ge hh hm (fun t => ?_) hhb
    have := hd2 t
    nlinarith [hpos t]
  · refine false_of_deriv_ge (h := fun s => -⟪a, γ s⟫) (d := fun t => -d t)
      (fun t => (hh t).neg) hm (fun t => ?_) (fun t => by rw [abs_neg]; exact hhb t)
    have := hd2 t
    nlinarith [hneg t]


/-- **Each line stays in its plane through the axis** (step 2). -/
theorem plane_invariant {p : P} {n : Space} (han : ⟪a, n⟫ = 0) (hpn : ⟪F p - c, n⟫ = 0)
    (t : ℝ) : ⟪F (flow hV t p) - c, n⟫ = 0 := by
  set γ : ℝ → Space := fun s => F (flow hV s p)
  have hγ := hT.hasDerivAt_line hV p
  set k : ℝ → Space := fun s => cross a (γ s - c)
  have hk0 : ∀ s, ⟪k s, k s⟫ ≠ 0 := fun s => by
    rw [ne_eq, inner_self_eq_zero]; exact hT.rot_ne_zero hR _
  set ℓ : ℝ → ℝ := fun s => (‖B (γ s)‖ ^ 2)⁻¹ * ⟪cross a (B (γ s)), k s⟫ / ⟪k s, k s⟫
  have hw : ∀ s, HasDerivAt (fun s => ⟪γ s - c, n⟫) (ℓ s * ⟪γ s - c, n⟫) s := fun s => by
    have h := ((hγ s).sub_const c).inner ℝ (hasDerivAt_const s n)
    simp only [inner_zero_right, zero_add] at h
    convert h using 1
    have hid := plane_identity a (B (γ s)) n (γ s - c)
    rw [han, mul_zero, add_zero, real_inner_comm (cross a (γ s - c)) (B (γ s)),
      hR.orth _ (hT.mem _), mul_zero, add_zero] at hid
    have hks := hk0 s
    simp only [ℓ, k, fieldX, inner_smul_left, RCLike.conj_to_real] at hks ⊢
    field_simp
    linear_combination (-(‖B (γ s)‖⁻¹ ^ 2)) * hid
  have hcγ : Continuous γ := hT.continuous_line hV p
  have hkc : Continuous k := (crossBilinear a).continuous.comp (hcγ.sub continuous_const)
  have hBc : Continuous fun s => B (γ s) :=
    (hT.compB_contDiff hR.vac).continuous.comp (continuous_flow_time hV p)
  have hℓc : Continuous ℓ :=
    ((hT.continuous_inv_normsq hR hV p).mul
      (((crossBilinear a).continuous.comp hBc).inner hkc)).div (hkc.inner hkc) hk0
  have := eq_zero_of_abs_deriv_le hw (hℓc.abs) (fun s => by rw [abs_mul]) (t₀ := 0)
    (by simpa [γ] using hpn) t
  simpa [γ] using this

end MagneticTorus

/-! ## The closed forms -/

/-- The pullback of `β = B♭`. -/
def betaT (B : Space → Space) (F : P → Space) : P → P →L[ℝ] ℝ := pullForm B F

/-- The rotation-twisted form `B × K`. -/
def bk (B : Space → Space) (a c : Space) (z : Space) : Space := cross (B z) (cross a (z - c))

/-- The pullback of `η = (B × K)♭`. -/
def etaT (B : Space → Space) (F : P → Space) (a c : Space) : P → P →L[ℝ] ℝ := pullForm (bk B a c) F

namespace MagneticTorus

variable (hT : MagneticTorus D B F) (hR : RotationSymmetry D B a c) (hV : PField (wX B F))
include hT

theorem betaT_wX (p : P) : betaT B F p (wX B F p) = 1 := by
  rw [betaT, pullForm_apply, hT.fderiv_wX, fieldX, inner_smul_right, real_inner_self_eq_norm_sq]
  exact inv_mul_cancel₀ (hT.norm_sq_pos p).ne'

theorem etaT_wX (p : P) : etaT B F a c p (wX B F p) = 0 := by
  rw [etaT, pullForm_apply, hT.fderiv_wX, fieldX, inner_smul_right, bk,
    inner_cross_cross_left, mul_zero]

theorem betaT_periodic : Periodic2 (betaT B F) := pullForm_periodic hT.periodic

theorem etaT_periodic : Periodic2 (etaT B F a c) := pullForm_periodic hT.periodic

theorem continuous_pullForm {G : Space → Space} (hG : Continuous fun p => G (F p)) :
    Continuous (pullForm G F) :=
  ((innerSL ℝ).continuous.comp hG).clm_comp (hT.contDiff.continuous_fderiv (by norm_num))

theorem continuous_betaT (hB : VacuumField D B) : Continuous (betaT B F) :=
  hT.continuous_pullForm (hT.compB_contDiff hB).continuous

theorem continuous_etaT (hB : VacuumField D B) : Continuous (etaT B F a c) :=
  hT.continuous_pullForm (((crossBilinear).continuous.comp
    (hT.compB_contDiff hB).continuous).clm_apply
    ((crossBilinear a).continuous.comp (hT.continuous.sub continuous_const)))

include hR

theorem exists_U : ∃ U : P → ℝ, ∀ p, HasFDerivAt U (betaT B F p) p :=
  exists_primitive_pullback (O := D) hT.mem hT.contDiff (fun _ hz => hasFDerivAt_B hR hz)
    (fun z hz u v => (curlOp_eq_zero_iff_inner _).1 (hR.vac.curl_eq_zero z hz) u v)

theorem exists_H : ∃ H : P → ℝ, ∀ p, HasFDerivAt H (etaT B F a c p) p := by
  have hG : ∀ z ∈ D, HasFDerivAt (bk B a c)
      (crossDeriv (B z) (cross a (z - c)) (fderiv ℝ B z) (crossBilinear a)) z := fun z hz => by
    have h := crossBilinear.hasFDerivAt_of_bilinear (hasFDerivAt_B hR hz)
      (hasFDerivAt_rot a c z)
    refine h.congr_fderiv ?_
    ext1 w
    simp [crossDeriv_apply, crossBilinear_apply, add_comm]
  refine exists_primitive_pullback (O := D) hT.mem hT.contDiff hG fun z hz u v => ?_
  refine (curlOp_eq_zero_iff_inner _).1 ?_ u v
  have hb : fderiv ℝ B z (cross a (z - c)) = crossBilinear a (B z) :=
    fderiv_rotK_of_bracket (hR.bracket z hz)
  have hdivB : divOp (fderiv ℝ B z) = 0 := hR.vac.div_eq_zero z hz
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_curlOp_crossDeriv, divOp_crossBilinear, hdivB, hb]
  simp

/-! ## Propagation of the tangency of `K` -/

omit hR in
/-- **`η = 0` is carried along the flow** (step 3). -/
theorem etaT_flow_eq_zero {H : P → ℝ} (hH : ∀ p, HasFDerivAt H (etaT B F a c p) p) {p : P}
    (h0 : etaT B F a c p = 0) (t : ℝ) : etaT B F a c (flow hV t p) = 0 := by
  have hcons : ∀ x s, H (flow hV s x) = H x :=
    const_of_fderiv_eq_zero hV hH (hT.etaT_wX)
  obtain ⟨K, hK⟩ := hV.exists_lipschitz
  set q := flow hV t p
  set φ := flow hV (-t)
  have hφq : φ q = p := flow_neg_flow hV t p
  have hp : HasFDerivAt H (0 : P →L[ℝ] ℝ) p := h0 ▸ hH p
  have hlo := hp.isLittleO.comp_tendsto (show Tendsto φ (𝓝 q) (𝓝 p) from
    hφq ▸ (continuous_flow hV (-t)).continuousAt)
  have hbo : (fun x => φ x - p) =O[𝓝 q] fun x => x - q := by
    refine Asymptotics.IsBigO.of_bound (Real.exp (K * |-t|)) (Eventually.of_forall fun x => ?_)
    rw [← hφq, ← dist_eq_norm, ← dist_eq_norm, mul_comm]
    exact dist_flow_le hV hK x q (-t)
  have hq : HasFDerivAt H (0 : P →L[ℝ] ℝ) q := by
    refine HasFDerivAt.of_isLittleO ((hlo.trans_isBigO hbo).congr_left fun x => ?_)
    simp only [Function.comp, zero_apply, sub_zero]
    rw [hcons x (-t), ← hφq, hcons q (-t)]
  exact (hH q).unique hq

/-! ## Local coordinates -/

omit hT hR in
theorem hasStrictFDerivAt_of_primitive {Φ : P → ℝ} {ω : P → P →L[ℝ] ℝ}
    (hΦ : ∀ p, HasFDerivAt Φ (ω p) p) (hω : Continuous ω) (p : P) :
    HasStrictFDerivAt Φ (ω p) p :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall hΦ) hω.continuousAt

/-- The angle coordinate about the axis, relative to the plane of `F p₀`. -/
def angle (a c x₀ z : Space) : ℝ :=
  ⟪cross a (x₀ - c), z - c⟫ * (⟪cross (cross a (x₀ - c)) a, z - c⟫)⁻¹

omit hT hR in
theorem angle_eq {x₀ z x : Space} (hz : ⟪cross (cross a (x₀ - c)) a, z - c⟫ ≠ 0)
    (hx : ⟪cross (cross a (x₀ - c)) a, x - c⟫ ≠ 0) (h : ⟪z - c, cross a (x - c)⟫ = 0) :
    angle a c x₀ z = angle a c x₀ x := by
  have hid := angle_identity a (x₀ - c) (x - c) (z - c)
  rw [h, mul_zero, real_inner_comm (cross (cross a (x₀ - c)) a) (x - c),
    real_inner_comm (cross a (x₀ - c)) (z - c), real_inner_comm (cross a (x₀ - c)) (x - c),
    real_inner_comm (cross (cross a (x₀ - c)) a) (z - c)] at hid
  unfold angle
  field_simp
  linear_combination hid

omit hT hR in
theorem coplanar {N z x : Space} (hN : N ≠ 0) (haN : ⟪a, N⟫ = 0) (hz : ⟪z - c, N⟫ = 0)
    (hx : ⟪x - c, N⟫ = 0) : ⟪z - c, cross a (x - c)⟫ = 0 := by
  rw [real_inner_comm]
  exact triple_eq_zero hN (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
    (by rwa [real_inner_comm])

/-- **Local coordinates `(U, angle)`** at a point where `η` vanishes. -/
theorem exists_injOn_angle {U : P → ℝ} (hU : ∀ p, HasFDerivAt U (betaT B F p) p) {p₀ : P}
    (h0 : etaT B F a c p₀ = 0) :
    ∃ N ∈ 𝓝 p₀, InjOn (fun p => (U p, angle a c (F p₀) (F p))) N ∧
      ∀ p ∈ N, ⟪cross (cross a (F p₀ - c)) a, F p - c⟫ ≠ 0 := by
  set K₀ := cross a (F p₀ - c)
  set m₀ := cross K₀ a
  have hK₀ : K₀ ≠ 0 := hT.rot_ne_zero hR p₀
  have hden0 : ⟪m₀, F p₀ - c⟫ ≠ 0 := by
    rw [real_inner_comm, inner_m_self, ne_eq, inner_self_eq_zero]; exact hK₀
  have hnum0 : ⟪K₀, F p₀ - c⟫ = 0 := by rw [real_inner_comm]; exact inner_self_rot a _
  have hFd : ∀ p, HasFDerivAt F (fderiv ℝ F p) p := fun p =>
    ((hT.contDiff.differentiable (by norm_num)) p).hasFDerivAt
  have hnum : ∀ p, HasFDerivAt (fun p => ⟪K₀, F p - c⟫)
      ((innerSL ℝ K₀).comp (fderiv ℝ F p)) p := fun p =>
    (innerSL ℝ K₀).hasFDerivAt.comp p ((hFd p).sub_const c)
  have hden : ∀ p, HasFDerivAt (fun p => ⟪m₀, F p - c⟫)
      ((innerSL ℝ m₀).comp (fderiv ℝ F p)) p := fun p =>
    (innerSL ℝ m₀).hasFDerivAt.comp p ((hFd p).sub_const c)
  have hinv : DifferentiableAt ℝ (fun p => (⟪m₀, F p - c⟫)⁻¹) p₀ :=
    (hden p₀).differentiableAt.inv hden0
  set ℓ : P →L[ℝ] ℝ := (⟪m₀, F p₀ - c⟫)⁻¹ • (innerSL ℝ K₀).comp (fderiv ℝ F p₀)
  have hφ : HasFDerivAt (fun p => angle a c (F p₀) (F p)) ℓ p₀ := by
    have h := (hnum p₀).mul hinv.hasFDerivAt
    rw [hnum0, zero_smul, zero_add] at h
    exact h
  have hFc2 : ContDiff ℝ 1 F := hT.contDiff.of_le (by norm_num)
  have hφc : ContDiffAt ℝ 1 (fun p => angle a c (F p₀) (F p)) p₀ := by
    unfold angle
    refine ContDiffAt.mul ?_ ?_
    · exact (contDiff_const.inner ℝ (hFc2.sub contDiff_const)).contDiffAt
    · exact (contDiff_const.inner ℝ (hFc2.sub contDiff_const)).contDiffAt.inv hden0
  have hφs : HasStrictFDerivAt (fun p => angle a c (F p₀) (F p)) ℓ p₀ := by
    exact hφc.hasStrictFDerivAt hφ one_ne_zero
  have hUs := hasStrictFDerivAt_of_primitive hU (hT.continuous_betaT hR.vac) p₀
  have hL : Function.Injective ((betaT B F p₀).prod ℓ) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
    apply hT.fderiv_injective p₀
    rw [map_zero]
    have h1 : ⟪fderiv ℝ F p₀ v, B (F p₀)⟫ = 0 := by
      rw [real_inner_comm]; exact hv.1
    have h2 : ⟪fderiv ℝ F p₀ v, K₀⟫ = 0 := by
      have := hv.2
      simp only [ℓ, smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, smul_eq_mul] at this
      rw [real_inner_comm]
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hden0)
    have h3 : ⟪fderiv ℝ F p₀ v, cross (B (F p₀)) K₀⟫ = 0 := by
      have := congrArg (fun f : P →L[ℝ] ℝ => f v) h0
      simp only [etaT, pullForm_apply, bk, zero_apply] at this
      rw [real_inner_comm]; exact this
    exact eq_zero_of_frame (hT.ne_zero p₀) hK₀
      (by rw [real_inner_comm]; exact hR.orth _ (hT.mem p₀)) h1 h2 h3
  obtain ⟨N, hN, hinj⟩ := exists_injOn (hUs.prodMk hφs) hL
  have hcont : ContinuousAt (fun p => ⟪m₀, F p - c⟫) p₀ := (hden p₀).continuousAt
  refine ⟨N ∩ {p | ⟪m₀, F p - c⟫ ≠ 0}, inter_mem hN (hcont.preimage_mem_nhds
    (isOpen_ne.mem_nhds hden0)), hinj.mono inter_subset_left, fun p hp => hp.2⟩

/-- **Local coordinates `(U, H)`** at a point where `η` does not vanish. -/
theorem exists_injOn_UH {U H : P → ℝ} (hU : ∀ p, HasFDerivAt U (betaT B F p) p)
    (hH : ∀ p, HasFDerivAt H (etaT B F a c p) p) {p₀ : P} (h0 : etaT B F a c p₀ ≠ 0) :
    ∃ N ∈ 𝓝 p₀, InjOn (fun p => (U p, H p)) N :=
  exists_injOn ((hasStrictFDerivAt_of_primitive hU (hT.continuous_betaT hR.vac) p₀).prodMk
    (hasStrictFDerivAt_of_primitive hH (hT.continuous_etaT hR.vac) p₀))
    (inj_two_forms (hT.betaT_wX p₀) (hT.etaT_wX p₀) h0)

/-! ## One return (step 3) -/

/-- **Some line returns** after a nonzero time. -/
theorem exists_return : ∃ p₁ : P, ∃ s₀ : ℝ, s₀ ≠ 0 ∧ p₁ ∈ Fix hV s₀ := by
  obtain ⟨U, hU⟩ := hT.exists_U hR
  obtain ⟨H, hH⟩ := hT.exists_H hR
  obtain ⟨M, hM0, hM⟩ := hV.exists_bound
  have hFd : ∀ p, HasFDerivAt F (fderiv ℝ F p) p := fun p =>
    ((hT.contDiff.differentiable (by norm_num)) p).hasFDerivAt
  -- the highest point
  obtain ⟨ps, hps⟩ := (show Periodic2 (fun p => ⟪a, F p⟫) from fun p k hk => by
    simp only [hT.periodic p k hk]).exists_isMax (continuous_const.inner hT.continuous)
  have hlm : IsLocalMax (fun p => ⟪a, F p⟫) ps := Eventually.of_forall hps
  have hda := hlm.hasFDerivAt_eq_zero ((innerSL ℝ a).hasFDerivAt.comp ps (hFd ps))
  have hperp : ∀ v, ⟪a, fderiv ℝ F ps v⟫ = 0 := fun v => by
    have := congrArg (fun f : P →L[ℝ] ℝ => f v) hda
    simpa using this
  have hη0 : etaT B F a c ps = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [etaT, pullForm_apply, bk, zero_apply]
    refine triple_eq_zero hR.ne ?_ (inner_cross_left_self a _) (hperp v)
    rw [← hT.fderiv_wB]; exact hperp _
  have hη : ∀ t, etaT B F a c (flow hV t ps) = 0 := hT.etaT_flow_eq_zero hV hH hη0
  -- the plane of the line
  set N := cross a (F ps - c)
  have hN : N ≠ 0 := hT.rot_ne_zero hR ps
  have haN : ⟪a, N⟫ = 0 := inner_cross_left_self a _
  have hplane : ∀ t, ⟪F (flow hV t ps) - c, N⟫ = 0 :=
    hT.plane_invariant hR hV haN (inner_self_rot a _)
  -- integer-time visits, reduced to the unit square
  have hred := fun n : ℕ => exists_latt_sub_mem (flow hV n ps)
  choose k hk hsq using hred
  set q : ℕ → P := fun n => flow hV n ps - k n
  have hFq : ∀ n, F (q n) = F (flow hV n ps) := fun n => by
    have := hT.periodic (q n) (k n) (hk n)
    simp only [q, sub_add_cancel] at this
    exact this.symm
  obtain ⟨py, -, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hsq
  have hηy : etaT B F a c py = 0 := by
    refine (isClosed_eq (hT.continuous_etaT hR.vac) continuous_const).mem_of_tendsto hlim
      (Eventually.of_forall fun n => ?_)
    change etaT B F a c (flow hV (φ n) ps - k (φ n)) = 0
    have := hT.etaT_periodic (a := a) (c := c) (flow hV (φ n) ps - k (φ n)) (k (φ n)) (hk _)
    rw [sub_add_cancel] at this
    rw [← this, hη]
  have hFy : ⟪F py - c, N⟫ = 0 := by
    refine (isClosed_eq ((hT.continuous.sub continuous_const).inner continuous_const)
      continuous_const).mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    change ⟪F (q (φ n)) - c, N⟫ = 0
    rw [hFq]; exact hplane _
  -- local coordinates at the limit point
  obtain ⟨Nb, hNb, hinj, hden⟩ := hT.exists_injOn_angle hR hU hηy
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hNb
  set ε : ℝ := min (1 / 4) (δ / (4 * (M + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hUc : Tendsto (fun n => U (q (φ n))) atTop (𝓝 (U py)) :=
    ((hU py).continuousAt.tendsto).comp hlim
  obtain ⟨j₁, hj₁⟩ := Metric.tendsto_atTop.mp hlim (δ / 2) (by positivity)
  obtain ⟨j₂, hj₂⟩ := Metric.tendsto_atTop.mp hUc ε hε
  set j := max j₁ j₂
  set n := φ j
  set m := φ (j + 1)
  have hnm : n < m := hφ (Nat.lt_succ_self j)
  have hqn : dist (q n) py < δ / 2 := hj₁ j (le_max_left _ _)
  have hqm : dist (q m) py < δ / 2 := hj₁ (j + 1) (by omega)
  have hun := hj₂ j (le_max_right _ _)
  have hum := hj₂ (j + 1) (by omega)
  rw [Real.dist_eq] at hun hum
  set σ := U (q m) - U (q n)
  have hσ : |σ| < 2 * ε := by
    simp only [σ]
    calc |U (q m) - U (q n)| ≤ |U (q m) - U py| + |U (q n) - U py| := by
          rw [← abs_neg (U (q n) - U py)]
          exact (abs_add_le _ _).trans_eq' (by ring_nf)
      _ < ε + ε := add_lt_add hum hun
      _ = 2 * ε := by ring
  set y := flow hV σ (q n)
  have hy : y ∈ Nb := by
    apply hball
    have h1 : dist y (q n) ≤ M * |σ| := by
      have := norm_flow_sub_le hV hM (q n) 0 σ
      rwa [flow_zero, sub_zero, ← dist_eq_norm] at this
    have h2 : M * |σ| ≤ δ / 2 := by
      have hε2 : ε ≤ δ / (4 * (M + 1)) := min_le_right _ _
      have : M * (2 * ε) ≤ δ / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have h4 : 4 * (M + 1) * ε ≤ δ := by
          rw [le_div_iff₀ (by positivity)] at hε2; linarith
        nlinarith
      exact (mul_le_mul_of_nonneg_left hσ.le hM0).trans this
    rw [mem_ball]
    calc dist y py ≤ dist y (q n) + dist (q n) py := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := by ring
  have hqmN : q m ∈ Nb := hball (by rw [mem_ball]; linarith [hqm])
  have hFy' : F y = F (flow hV (n + σ) ps) := by
    simp only [y, q]
    rw [flow_sub_latt hV σ _ (hk n), flow_add]
    have := hT.periodic (flow hV σ (flow hV n ps) - k n) (k n) (hk n)
    rw [sub_add_cancel] at this
    exact this.symm
  have hcop : ⟪F y - c, cross a (F (q m) - c)⟫ = 0 := by
    rw [hFy', hFq]
    exact coplanar hN haN (hplane _) (hplane _)
  have hyq : y = q m := hinj hy hqmN (by
    simp only [Prod.mk.injEq]
    refine ⟨?_, angle_eq (hden y hy) (hden _ hqmN) hcop⟩
    rw [add_of_fderiv_eq_one hV hU (hT.betaT_wX)]
    simp only [σ]; ring)
  -- the return
  refine ⟨flow hV (n + σ) ps, m - (n + σ), ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ m - n := by
      have : n + 1 ≤ m := hnm
      have : ((n : ℝ) + 1) ≤ m := by exact_mod_cast this
      linarith
    have h2 : |σ| < 1 := by
      have : ε ≤ 1 / 4 := min_le_left _ _
      linarith
    have := le_abs_self σ
    intro h; linarith
  · change flow hV (m - (n + σ)) (flow hV (n + σ) ps) - flow hV (n + σ) ps ∈ latt
    rw [← flow_add, add_sub_cancel]
    have e1 : y = flow hV (n + σ) ps - k n := by
      simp only [y, q]; rw [flow_sub_latt hV σ _ (hk n), flow_add]
    have e2 : flow hV (↑m) ps = flow hV (n + σ) ps - k n + k m := by
      rw [← e1, hyq]; simp only [q, sub_add_cancel]
    rw [e2]
    have : flow hV (↑n + σ) ps - k n + k m - flow hV (↑n + σ) ps = k m - k n := by abel
    rw [this]
    exact sub_mem_latt (hk m) (hk n)

/-! ## Return sets are open (step 4) -/

theorem isOpen_fix (s : ℝ) : IsOpen (Fix hV s) := by
  obtain ⟨U, hU⟩ := hT.exists_U hR
  obtain ⟨H, hH⟩ := hT.exists_H hR
  refine isOpen_iff_mem_nhds.mpr fun p₀ hp₀ => ?_
  set k₀ := flow hV s p₀ - p₀
  have hk₀ : k₀ ∈ latt := hp₀
  set g : P → P := fun p => flow hV s p - k₀
  have hg : Continuous g := (continuous_flow hV s).sub continuous_const
  have hg0 : g p₀ = p₀ := by simp only [g, k₀]; abel
  have hgN : ∀ {N : Set P}, N ∈ 𝓝 p₀ → g ⁻¹' N ∈ 𝓝 p₀ := fun hN =>
    hg.continuousAt.preimage_mem_nhds (by rwa [hg0])
  -- `U` is preserved by `g`
  obtain ⟨C, hC⟩ := exists_shift_const hU (hT.betaT_periodic) hk₀
  have hUs : ∀ p, U (flow hV s p) = U p + s := fun p =>
    add_of_fderiv_eq_one hV hU (hT.betaT_wX) p s
  have hgU : ∀ p, U (g p) = U p := fun p => by
    have h1 := hC (g p)
    have h2 := hC p₀
    simp only [g, sub_add_cancel] at h1
    have h3 := hUs p₀
    rw [show flow hV s p₀ = p₀ + k₀ by simp only [k₀]; abel, h2] at h3
    rw [hUs] at h1
    linarith
  have hfix : ∀ p, g p = p → p ∈ Fix hV s := fun p hp => by
    change flow hV s p - p ∈ latt
    have : flow hV s p - p = k₀ := by
      have := congrArg (· + k₀) hp
      simp only [g, sub_add_cancel] at this
      rw [this]; abel
    rw [this]; exact hk₀
  by_cases hη : etaT B F a c p₀ = 0
  · obtain ⟨N, hN, hinj, hden⟩ := hT.exists_injOn_angle hR hU hη
    filter_upwards [hN, hgN hN] with p hp hgp
    refine hfix p (hinj hgp hp ?_)
    simp only [Prod.mk.injEq]
    refine ⟨hgU p, angle_eq (hden _ hgp) (hden _ hp) ?_⟩
    have hF : F (g p) = F (flow hV s p) := by
      have := hT.periodic (g p) k₀ hk₀
      simp only [g, sub_add_cancel] at this
      exact this.symm
    rw [hF]
    exact hT.plane_invariant hR hV (inner_cross_left_self a _) (inner_self_rot a _) s
  · obtain ⟨N, hN, hinj⟩ := hT.exists_injOn_UH hR hU hH hη
    obtain ⟨C', hC'⟩ := exists_shift_const hH (hT.etaT_periodic) hk₀
    have hHs : ∀ p, H (flow hV s p) = H p := fun p => const_of_fderiv_eq_zero hV hH (hT.etaT_wX) p s
    have hgH : ∀ p, H (g p) = H p := fun p => by
      have h1 := hC' (g p)
      have h2 := hC' p₀
      simp only [g, sub_add_cancel] at h1
      have h3 := hHs p₀
      rw [show flow hV s p₀ = p₀ + k₀ by simp only [k₀]; abel, h2] at h3
      rw [hHs] at h1
      linarith
    filter_upwards [hN, hgN hN] with p hp hgp
    exact hfix p (hinj hgp hp (by simp only [hgU, hgH]))

/-! ## The common period -/

/-- **The common period** in the parameter plane: every point returns modulo `ℤ²` exactly at
the multiples of one `A > 0`. -/
theorem common_period_torus : ∃ A > 0, ∀ s p, p ∈ Fix hV s ↔ ∃ n : ℤ, s = n * A := by
  obtain ⟨U, hU⟩ := hT.exists_U hR
  obtain ⟨p₁, s₀, hs₀, hp₁⟩ := hT.exists_return hR hV
  exact common_period hV hU (hT.betaT_wX) (hT.isOpen_fix hR hV) hs₀ hp₁

/-- **The class of the lines.** Over one period all lines are displaced by the same nonzero
lattice vector. -/
theorem orbit_class {A : ℝ} (hA : 0 < A) (hfix : ∀ p, p ∈ Fix hV A) :
    ∃ k ∈ latt, k ≠ 0 ∧ ∀ p, flow hV A p = p + k := by
  obtain ⟨U, hU⟩ := hT.exists_U hR
  set g : P → P := fun p => flow hV A p - p
  have hg : Continuous g := (continuous_flow hV A).sub continuous_id
  have hS : IsClopen {p | g p = g 0} := by
    refine ⟨isClosed_eq hg continuous_const, isOpen_iff_mem_nhds.mpr fun p hp => ?_⟩
    have hball : ∀ᶠ x in 𝓝 p, dist (g x) (g p) < 1 :=
      Metric.tendsto_nhds.mp hg.continuousAt 1 one_pos
    filter_upwards [hball] with x hx
    have hd : g x - g p ∈ latt := sub_mem_latt (hfix x) (hfix p)
    have := latt_eq_zero hd (by rwa [← dist_eq_norm])
    change g x = g 0
    rw [← hp]; exact sub_eq_zero.mp this
  have hall := (isClopen_iff.mp hS).resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨0, rfl⟩)
  refine ⟨g 0, hfix 0, fun h0 => ?_, fun p => ?_⟩
  · have h1 := add_of_fderiv_eq_one hV hU (hT.betaT_wX) 0 A
    have : flow hV A 0 = 0 := by simpa [g] using h0
    rw [this] at h1
    linarith
  · have : g p = g 0 := by
      have := Set.eq_univ_iff_forall.mp hall p
      exact this
    rw [← this]
    simp only [g]
    abel

end MagneticTorus

end PlasmaLean.Fields.MagTorus
