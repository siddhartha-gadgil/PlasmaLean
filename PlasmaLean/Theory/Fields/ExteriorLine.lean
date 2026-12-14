/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorTorus
public import Mathlib.LinearAlgebra.Trace

/-!
# Field tori about an arbitrary line, and nontriviality of an exterior field

Two pieces of glue for the exterior-rigidity paper (§[formal], "Extent of the verification").

**Field tori about a line** (paper, Definition [torus]: "a field torus about a given line is
defined by using an orientation-preserving rigid motion taking this line to the `z`-axis,
transforming the field as well"). For a rotation `ρ` (a linear isometry preserving the cross
product, i.e. orientation-preserving) and `d : Space`, the rigid motion `g y = ρ y + d` takes the
`z`-axis to the line `ℓ = {d + t ρ e_z}`, and

* `motionField ρ d B y = ρ⁻¹ (B (ρ y + d))` is the field in the moved frame;
* `IotaOnTorusAbout ρ d B R z ι := IotaOnTorus (motionField ρ d B) R z ι` is a field torus about
  `ℓ` with transform `ι`; its points are `ρ (cylPoint (R θ φ) φ (z θ φ)) + d`.

The exterior hypotheses move with the field: `VacuumField.motion` (div and curl are invariant:
`divOp_conj`, `curlOp_conj_eq_zero_iff`), `rankForm_motion` (`R(B)` is invariant under rigid
motions), `exterior_motion` (exterior containment and `O(‖x‖⁻³)` decay, with new constants).
Hence the torus theorems hold for every line:

* `VacuumField.exterior_iota_zero_about_of_poleTest`,
  `VacuumField.exterior_iota_zero_about_of_rank_of_poleTest`,
  `VacuumField.rank_dense_about_of_poleTest`
  (the unconditional forms `exterior_iota_zero_about`, `exterior_iota_zero_about_of_rank`,
  `rank_dense_about` are in the on-demand module `ExteriorRigidityFull`).

**Nontriviality** (paper, §[formal]: "the formal hypothesis that `B` is nonzero at points of
arbitrarily large norm is equivalent in our setting to `B ≢ 0`"):
`VacuumField.exists_far_ne_iff`, by analyticity on the connected region.
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Vacuum PlasmaLean.Contract PlasmaLean.Fields.QSRank

/-! ## Nontriviality at infinity -/

/-- **`B` is nonzero at points of arbitrarily large norm iff `B ≢ 0` on `D`**, for a vacuum
field on a connected region containing the exterior of a ball. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exists_far_ne_iff {D : Set Space}
    {B : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D) {R₁ : ℝ}
    (hext : {x : Space | R₁ < ‖x‖} ⊆ D) :
    (∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) ↔ ∃ x ∈ D, B x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨x, hx, hne⟩ := h R₁
    exact ⟨x, hext hx, hne⟩
  · rintro ⟨x, hx, hne⟩ r
    by_contra hcon
    push Not at hcon
    set r' : ℝ := max (max r R₁) 0 + 1 with hr'
    have hr'0 : 0 < r' := by positivity
    set x₀ : Space := EuclideanSpace.single 0 r' with hx₀
    have hnx₀ : ‖x₀‖ = r' := by simp [x₀, abs_of_pos hr'0]
    have hlt : max r R₁ < ‖x₀‖ := by
      rw [hnx₀]; linarith [le_max_left (max r R₁) 0]
    have hev : B =ᶠ[𝓝 x₀] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with y hy
      exact hcon y (lt_of_le_of_lt (le_max_left _ _) hy)
    have hx₀D : x₀ ∈ D := hext (lt_of_le_of_lt (le_max_right _ _) hlt)
    exact hne (hB.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hD hx₀D hev hx)

/-! ## Rigid motions -/

section Motion

variable (ρ : Space ≃ₗᵢ[ℝ] Space) (d : Space)

/-- The rotation `ρ` as a continuous linear map. -/
abbrev motL : Space →L[ℝ] Space := ρ.toContinuousLinearEquiv

/-- **The field in the frame moved by `g y = ρ y + d`**: `y ↦ ρ⁻¹ (B (ρ y + d))`. -/
def motionField (B : Space → Space) : Space → Space := fun y => ρ.symm (B (ρ y + d))

/-- **A field torus about the line `{d + t ρ e_z}`** with rotational transform `ι` (paper,
Definition [torus]): the moved field `motionField ρ d B` has the field torus `(R, z, ι)` about
the `z`-axis. Its points in the original frame are `ρ (cylPoint (R θ φ) φ (z θ φ)) + d`. -/
def IotaOnTorusAbout (B : Space → Space) (R z : ℝ → ℝ → ℝ) (ι : ℝ) : Prop :=
  IotaOnTorus (motionField ρ d B) R z ι

/-- The `z`-axis case: `ρ = id`, `d = 0`. -/
theorem iotaOnTorusAbout_refl {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι : ℝ} :
    IotaOnTorusAbout (LinearIsometryEquiv.refl ℝ Space) 0 B R z ι ↔ IotaOnTorus B R z ι := by
  have : motionField (LinearIsometryEquiv.refl ℝ Space) 0 B = B := by
    funext y; simp [motionField, LinearIsometryEquiv.symm_apply_eq]
  rw [IotaOnTorusAbout, this]

/-- The divergence is the trace. -/
theorem divOp_eq_trace (L : Space →L[ℝ] Space) :
    divOp L = LinearMap.trace ℝ Space (L : Space →ₗ[ℝ] Space) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [divOp, Matrix.trace, LinearMap.toMatrix_apply]

/-- **The divergence is invariant under conjugation by an isometry.** -/
theorem divOp_conj (L : Space →L[ℝ] Space) :
    divOp ((motL ρ.symm).comp (L.comp (motL ρ))) = divOp L := by
  rw [divOp_eq_trace, divOp_eq_trace, ← LinearMap.trace_conj' (L : Space →ₗ[ℝ] Space)
    ρ.symm.toLinearEquiv]
  congr 1

/-- **Curl-free means a symmetric Jacobian**, in coordinate-free form. -/
theorem curlOp_eq_zero_iff_inner (L : Space →L[ℝ] Space) :
    curlOp L = 0 ↔ ∀ u v : Space, ⟪L u, v⟫ = ⟪L v, u⟫ := by
  rw [curlOp_eq_zero_iff]
  have key : ∀ u : Space,
      L u = u 0 • L (coordVec 0) + u 1 • L (coordVec 1) + u 2 • L (coordVec 2) := by
    intro u
    conv_lhs => rw [show u = u 0 • coordVec 0 + u 1 • coordVec 1 + u 2 • coordVec 2 by
      ext i; fin_cases i <;> simp]
    simp only [map_add, map_smul]
  constructor
  · intro h u v
    rw [key u, key v]
    simp only [inner_add_left, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial]
    rw [h 1 0, h 2 0, h 2 1]
    ring
  · intro h i j
    have := h (coordVec j) (coordVec i)
    simpa [EuclideanSpace.inner_single_right] using this

/-- **Curl-freeness is invariant under conjugation by an isometry.** -/
theorem curlOp_conj_eq_zero_iff (L : Space →L[ℝ] Space) :
    curlOp ((motL ρ.symm).comp (L.comp (motL ρ))) = 0 ↔ curlOp L = 0 := by
  rw [curlOp_eq_zero_iff_inner, curlOp_eq_zero_iff_inner]
  have hin : ∀ u v : Space, ⟪(motL ρ.symm).comp (L.comp (motL ρ)) u, v⟫ = ⟪L (ρ u), ρ v⟫ := by
    intro u v
    rw [← LinearIsometryEquiv.inner_map_map ρ]
    simp
  simp only [hin]
  constructor
  · intro h u v
    simpa using h (ρ.symm u) (ρ.symm v)
  · intro h u v
    exact h _ _

variable {ρ d}

theorem hasFDerivAt_motionField {B : Space → Space} {y : Space} {L : Space →L[ℝ] Space}
    (h : HasFDerivAt B L (ρ y + d)) :
    HasFDerivAt (motionField ρ d B) ((motL ρ.symm).comp (L.comp (motL ρ))) y := by
  have hg : HasFDerivAt (fun y => ρ y + d) (motL ρ) y :=
    (motL ρ).hasFDerivAt.add_const d
  exact (motL ρ.symm).hasFDerivAt.comp y (h.comp y hg)

theorem continuous_motion : Continuous (fun y : Space => ρ y + d) := by fun_prop

/-- **A rigid motion carries vacuum fields to vacuum fields.** -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.motion {D : Set Space} {B : Space → Space}
    (hB : VacuumField D B) :
    VacuumField ((fun y => ρ y + d) ⁻¹' D) (motionField ρ d B) := by
  have hderiv : ∀ y ∈ (fun y => ρ y + d) ⁻¹' D,
      fderiv ℝ (motionField ρ d B) y =
        (motL ρ.symm).comp ((fderiv ℝ B (ρ y + d)).comp (motL ρ)) := by
    intro y hy
    have hd : DifferentiableAt ℝ B (ρ y + d) :=
      (hB.contDiffOn.contDiffAt (hB.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
    exact (hasFDerivAt_motionField hd.hasFDerivAt).fderiv
  refine ⟨hB.isOpen.preimage continuous_motion, ?_, ?_, ?_⟩
  · have hg : ContDiff ℝ 2 (fun y : Space => ρ y + d) :=
      ((motL ρ).contDiff).add contDiff_const
    exact (motL ρ.symm).contDiff.comp_contDiffOn
      (hB.contDiffOn.comp hg.contDiffOn (fun y hy => hy))
  · intro y hy
    rw [fieldDiv, hderiv y hy, divOp_conj]
    exact hB.div_eq_zero _ hy
  · intro y hy
    rw [fieldCurl, hderiv y hy, curlOp_conj_eq_zero_iff]
    exact hB.curl_eq_zero _ hy

/-- The moved region is the image under the inverse motion. -/
theorem preimage_motion_eq_image (D : Set Space) :
    (fun y => ρ y + d) ⁻¹' D = (fun x => ρ.symm (x - d)) '' D := by
  ext y
  constructor
  · intro hy
    exact ⟨ρ y + d, hy, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

theorem isPreconnected_motion {D : Set Space} (hD : IsPreconnected D) :
    IsPreconnected ((fun y => ρ y + d) ⁻¹' D) := by
  rw [preimage_motion_eq_image]
  exact hD.image _ (by fun_prop : Continuous fun x : Space => ρ.symm (x - d)).continuousOn

/-- **Exterior containment and decay move with the field**, with new constants. -/
theorem exterior_motion {D : Set Space} {B : Space → Space} {R₁ C : ℝ} (hR : 0 < R₁)
    (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ)) :
    ∃ R' C' : ℝ, 0 < R' ∧ {x : Space | R' < ‖x‖} ⊆ (fun y => ρ y + d) ⁻¹' D ∧
      ∀ y : Space, R' < ‖y‖ → ‖motionField ρ d B y‖ ≤ C' * ‖y‖ ^ (-3 : ℝ) := by
  have hgy : ∀ y : Space, ‖y‖ - ‖d‖ ≤ ‖ρ y + d‖ := fun y => by
    have := norm_sub_norm_le (ρ y + d) (-d)
    simp only [sub_neg_eq_add, norm_neg] at this
    have h2 := norm_add_le (ρ y + d) (-d)
    simp only [add_neg_cancel_right, norm_neg, LinearIsometryEquiv.norm_map] at h2
    linarith
  have hnd := norm_nonneg d
  refine ⟨2 * (R₁ + ‖d‖), 8 * |C|, by positivity, fun y hy => ?_, fun y hy => ?_⟩
  · have hy' : 2 * (R₁ + ‖d‖) < ‖y‖ := hy
    exact hext (show R₁ < ‖ρ y + d‖ by linarith [hgy y])
  · have hg := hgy y
    have hgR : R₁ < ‖ρ y + d‖ := by linarith
    have hgpos : 0 < ‖ρ y + d‖ := by linarith
    have hypos : 0 < ‖y‖ := by linarith
    have hhalf : ‖y‖ / 2 ≤ ‖ρ y + d‖ := by linarith
    have hB := hdec _ hgR
    rw [motionField, LinearIsometryEquiv.norm_map]
    have hr : ∀ t : ℝ, 0 < t → t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := fun t ht => by
      rw [Real.rpow_neg ht.le]; norm_cast
    rw [hr _ hgpos] at hB
    rw [hr _ hypos]
    have hinv : (‖ρ y + d‖ ^ 3)⁻¹ ≤ ((‖y‖ / 2) ^ 3)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hhalf 3)
    have h8 : ((‖y‖ / 2) ^ 3)⁻¹ = 8 * (‖y‖ ^ 3)⁻¹ := by
      field_simp; norm_num
    calc ‖B (ρ y + d)‖ ≤ C * (‖ρ y + d‖ ^ 3)⁻¹ := hB
      _ ≤ |C| * (‖ρ y + d‖ ^ 3)⁻¹ := by gcongr; exact le_abs_self C
      _ ≤ |C| * ((‖y‖ / 2) ^ 3)⁻¹ := by gcongr
      _ = 8 * |C| * (‖y‖ ^ 3)⁻¹ := by rw [h8]; ring

/-- The translated field `x ↦ B (x + d)`. -/
def trField (e : Space) (B : Space → Space) : Space → Space := fun x => B (x + e)

theorem along_tr (B : Space → Space) (f : Space → ℝ) (y : Space) :
    along (trField d B) (fun z => f (z + d)) y = along B f (y + d) := by
  simp only [along, fderiv_comp_add_right]; rfl

theorem qB_tr (B : Space → Space) : qB (trField d B) = fun y => qB B (y + d) := rfl

theorem pB_tr (B : Space → Space) : pB (trField d B) = fun y => pB B (y + d) := by
  funext y; rw [pB, qB_tr, along_tr]; rfl

theorem wB_tr (B : Space → Space) : wB (trField d B) = fun y => wB B (y + d) := by
  funext y; rw [wB, pB_tr, along_tr]; rfl

theorem gradient_tr (f : Space → ℝ) (y : Space) :
    gradient (fun z => f (z + d)) y = gradient f (y + d) := by
  simp only [gradient, fderiv_comp_add_right]

/-- **`R(B)` is invariant under translations.** -/
theorem rankForm_tr (B : Space → Space) (y : Space) :
    rankForm (trField d B) y = rankForm B (y + d) := by
  rw [rankForm, qB_tr, pB_tr, wB_tr, gradient_tr, gradient_tr, gradient_tr, rankForm]

/-- **`R(B)` is invariant under orientation-preserving rigid motions.** -/
theorem rankForm_motion (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b)) (B : Space → Space)
    (y : Space) : rankForm (motionField ρ d B) y = rankForm B (ρ y + d) := by
  have : motionField ρ d B = conjField ρ (trField d B) := rfl
  rw [this, rankForm_conj hρ, rankForm_tr]

end Motion

/-! ## Torus theorems about an arbitrary line -/

variable {ρ : Space ≃ₗᵢ[ℝ] Space} {d : Space}

/-- **No rotational transform about any line, rank form**: as
`exterior_iota_zero_of_rank_of_poleTest`, for a field torus about the line `{d + t ρ e_z}` lying
in `D`, with `ρ` orientation-preserving. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_iota_zero_about_of_rank_of_poleTest
    (hP : PoleTest) {D : Set Space} {B : Space → Space} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hrank : ∀ x ∈ D, rankForm B x = 0) (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b))
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (hι : IotaOnTorusAbout ρ d B R z ι)
    (hFD : ∀ θ φ, ρ (cylPoint (R θ φ) φ (z θ φ)) + d ∈ D) : ι = 0 := by
  obtain ⟨R', C', hR', hext', hdec'⟩ := exterior_motion (ρ := ρ) (d := d) hR hext hdec
  exact (hB.motion (ρ := ρ) (d := d)).exterior_iota_zero_of_rank_of_poleTest hP
    (isPreconnected_motion hD) hR' hext' hdec'
    (fun y hy => by rw [rankForm_motion hρ]; exact hrank _ hy) hι hFD

/-- **No rotational transform about any line**: as `exterior_iota_zero_of_poleTest`, for a field
torus about the line `{d + t ρ e_z}` lying in `D`, with `ρ` orientation-preserving. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_iota_zero_about_of_poleTest
    (hP : PoleTest) {D T : Set Space} {B ξ : Space → Space} {ψ : Space → ℝ}
    (hB : VacuumField D B) (hD : IsPreconnected D) {R₁ C : ℝ} (hR : 0 < R₁)
    (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ)) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x)
    (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b))
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (hι : IotaOnTorusAbout ρ d B R z ι)
    (hFD : ∀ θ φ, ρ (cylPoint (R θ φ) φ (z θ φ)) + d ∈ D) : ι = 0 :=
  hB.exterior_iota_zero_about_of_rank_of_poleTest hP hD hR hext hdec
    (hB.rankForm_eq_zero_of_weakQS hD hTD hT hx₀ h hψ) hρ hι hFD

/-- **Density of the obstruction, any line**: as `rank_dense_of_poleTest`, for a field torus
with `ι ≠ 0` about the line `{d + t ρ e_z}` lying in `D`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rank_dense_about_of_poleTest (hP : PoleTest)
    {D : Set Space} {B : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D)
    {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b))
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (hT : IotaOnTorusAbout ρ d B R z ι)
    (hFD : ∀ θ φ, ρ (cylPoint (R θ φ) φ (z θ φ)) + d ∈ D) (hι : ι ≠ 0) :
    IsOpen {x | x ∈ D ∧ rankForm B x ≠ 0} ∧ D ⊆ closure {x | x ∈ D ∧ rankForm B x ≠ 0} := by
  have hcont : ContinuousOn (rankForm B) D :=
    (analyticOnNhd_rankForm hB.analyticOnNhd).continuousOn
  refine ⟨hcont.isOpen_inter_preimage hB.isOpen isOpen_ne, fun x hx => ?_⟩
  rw [_root_.mem_closure_iff]
  intro O hO hxO
  by_contra hcon
  have hU0 : ∀ y ∈ O ∩ D, rankForm B y = 0 := fun y hy => by
    by_contra hy0
    exact hcon ⟨y, hy.1, hy.2, hy0⟩
  have hzero : rankForm B =ᶠ[𝓝 x] 0 :=
    Filter.mem_of_superset ((hO.inter hB.isOpen).mem_nhds ⟨hxO, hx⟩) fun y hy => hU0 y hy
  have hall : ∀ y ∈ D, rankForm B y = 0 := fun y hy =>
    (analyticOnNhd_rankForm hB.analyticOnNhd).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hD hx hzero hy
  exact hι (hB.exterior_iota_zero_about_of_rank_of_poleTest hP hD hR hext hdec hall hρ hT hFD)

end PlasmaLean.Fields.PoleJet
