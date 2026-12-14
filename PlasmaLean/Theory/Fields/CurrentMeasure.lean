/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.FilamentSmooth
public import PlasmaLean.Theory.Fields.Maxwell
public import PlasmaLean.Theory.Fields.FormBridges
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Biot–Savart fields of compactly supported currents (paper, Proposition [currents])

A compactly supported finite vector-valued Borel measure `J` is written `J = j μ` with `μ` a
finite positive measure carried by a compact set `K` (`μ Kᶜ = 0`) and `j` a bounded measurable
density (every finite vector measure has this form with `|j| = 1`, by the polar decomposition;
an integrable current density `j` with compact support is `J = (j / |j|) |j| dx`). The condition
`div J = 0` in the sense of distributions is `DivFreeCurrent μ j`:
`∫ ⟪∇φ, j⟫ dμ = 0` for every smooth compactly supported `φ`.

The Biot–Savart field is `B x = (4π)⁻¹ ∫ j(y) × (x − y) / |x − y|³ dμ(y)` (`biotSavartMeasure`).

Main results.
* `contDiffOn_biotSavartMeasure`: `B` is `C^∞` on `Kᶜ`.
* `vacuumField_biotSavartMeasure`: if `div J = 0`, `B` is a vacuum field on `Kᶜ`.
* `integral_current_eq_zero`: if `div J = 0`, `∫ dJ = 0`.
* `biotSavartMeasure_decay`: if `div J = 0`, `B = O(|x|⁻³)` at infinity, in the form used by
  the exterior rigidity theorem.

The divergence identity is pointwise (`divergence_cross_inverseCube`). For the curl, the
integrand's curl is `−M(x − y) j(y)` with `M = D(r / |r|³)` symmetric
(`curl_cross_inverseCube`), and `⟪w, M(x − y) j(y)⟫ = −⟪∇_y ⟪w, (x − y)/|x − y|³⟫, j(y)⟫`
integrates to zero against `div J = 0` after a smooth cut-off equal to one near `K` and
vanishing near `x` (`integral_fderiv_current_eq_zero`).
-/

open scoped RealInnerProductSpace Gradient
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields

universe u

/-! ## Differentiation under a compactly carried finite measure -/

theorem ae_mem_of_measure_compl {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Set α}
    (hμK : μ Kᶜ = 0) : ∀ᵐ y ∂μ, y ∈ K := by
  simpa using (compl_mem_ae_iff (μ := μ) (s := Kᶜ)).mpr hμK

section General

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]


theorem aestronglyMeasurable_of_continuousOn_carrier {F : Type*} [NormedAddCommGroup F]
    {μ : Measure E} {K : Set E} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    {f : E → F} (hf : ContinuousOn f K) : AEStronglyMeasurable f μ := by
  have h := hf.aestronglyMeasurable (μ := μ) hK.isClosed.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_of_measure_compl hμK)] at h

/-- **Differentiation under a compactly carried finite measure.** If `Φ` is `C¹` on an open set
`V`, `μ` is a finite measure carried by a compact set `K`, `A` is a bounded measurable family of
linear maps and `x - y ∈ V` for `y ∈ K`, then `z ↦ ∫ A y (Φ (z - y)) dμ` has derivative
`∫ A y ∘ DΦ(x - y) dμ` at `x`. -/
theorem hasFDerivAt_integral_comp_sub_measure (Φ : E → H) {V : Set E} (hV : IsOpen V)
    (hΦ : ContDiffOn ℝ 1 Φ V) {μ : Measure E} [IsFiniteMeasure μ] {K : Set E}
    (hK : IsCompact K) (hμK : μ Kᶜ = 0) {A : E → H →L[ℝ] G} (hAm : AEStronglyMeasurable A μ)
    {MA : ℝ} (hAb : ∀ y, ‖A y‖ ≤ MA) {x : E} (hx : ∀ y ∈ K, x - y ∈ V) :
    HasFDerivAt (fun z => ∫ y, A y (Φ (z - y)) ∂μ)
      (∫ y, (A y).comp (fderiv ℝ Φ (x - y)) ∂μ) x := by
  set S := (fun y => x - y) '' K with hS
  have hScpt : IsCompact S := hK.image (continuous_const.sub continuous_id)
  have hSV : S ⊆ V := by rintro _ ⟨y, hy, rfl⟩; exact hx y hy
  obtain ⟨δ, hδ, hδV⟩ := hScpt.exists_cthickening_subset_open hV hSV
  have hKδ : IsCompact (cthickening δ S) := hScpt.cthickening
  have hDΦ : ContinuousOn (fderiv ℝ Φ) V := hΦ.continuousOn_fderiv_of_isOpen hV le_rfl
  obtain ⟨M, hM⟩ := hKδ.exists_bound_of_continuousOn (hDΦ.mono hδV)
  obtain ⟨MΦ, hMΦ⟩ := hKδ.exists_bound_of_continuousOn (hΦ.continuousOn.mono hδV)
  have near (z : E) (hz : z ∈ ball x δ) (y : E) (hy : y ∈ K) :
      z - y ∈ cthickening δ S := by
    apply mem_cthickening_of_dist_le _ (x - y) _ _ (mem_image_of_mem (fun y => x - y) hy)
    rw [dist_sub_right]
    exact (mem_ball.mp hz).le
  have nearV (z : E) (hz : z ∈ ball x δ) (y : E) (hy : y ∈ K) : z - y ∈ V :=
    hδV (near z hz y hy)
  have hKae := ae_mem_of_measure_compl hμK
  have hpair : Continuous fun p : (H →L[ℝ] G) × H => p.1 p.2 :=
    isBoundedBilinearMap_apply.continuous
  have hpair' : Continuous fun p : (H →L[ℝ] G) × (E →L[ℝ] H) => p.1.comp p.2 :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := H) (G := G)).continuous
  have hmeas (z : E) (hz : z ∈ ball x δ) :
      AEStronglyMeasurable (fun y => A y (Φ (z - y))) μ := by
    have h1 : AEStronglyMeasurable (fun y => Φ (z - y)) μ :=
      aestronglyMeasurable_of_continuousOn_carrier hK hμK
        (hΦ.continuousOn.comp (continuousOn_const.sub continuousOn_id)
          fun y hy => nearV z hz y hy)
    exact hpair.comp_aestronglyMeasurable (hAm.prodMk h1)
  have hxb : x ∈ ball x δ := mem_ball_self hδ
  have hmeas' : AEStronglyMeasurable (fun y => (A y).comp (fderiv ℝ Φ (x - y))) μ := by
    have h1 : AEStronglyMeasurable (fun y => fderiv ℝ Φ (x - y)) μ :=
      aestronglyMeasurable_of_continuousOn_carrier hK hμK
        (hDΦ.comp (continuousOn_const.sub continuousOn_id) fun y hy => hx y hy)
    exact hpair'.comp_aestronglyMeasurable (hAm.prodMk h1)
  have hint : Integrable (fun y => A y (Φ (x - y))) μ := by
    refine Integrable.of_bound (hmeas x hxb) (MA * MΦ) ?_
    filter_upwards [hKae] with y hy
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hAb y) (hMΦ _ (near x hxb y hy)) (norm_nonneg _)
        ((norm_nonneg _).trans (hAb y)))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => MA * M)
    (ball_mem_nhds x hδ) (Filter.mem_of_superset (ball_mem_nhds x hδ) hmeas) hint hmeas'
    (by
      filter_upwards [hKae] with y hy z hz
      refine (ContinuousLinearMap.opNorm_comp_le (A y) (fderiv ℝ Φ (z - y))).trans ?_
      exact mul_le_mul (hAb y) (hM _ (near z hz y hy)) (norm_nonneg _)
        ((norm_nonneg _).trans (hAb y)))
    (integrable_const _)
    (by
      filter_upwards [hKae] with y hy z hz
      have hd : HasFDerivAt Φ (fderiv ℝ Φ (z - y)) (z - y) :=
        ((hΦ.differentiableOn one_ne_zero _ (nearV z hz y hy)).differentiableAt
          (hV.mem_nhds (nearV z hz y hy))).hasFDerivAt
      have h2 := (A y).hasFDerivAt.comp z (hd.comp z ((hasFDerivAt_id z).sub_const y))
      convert h2 using 1 <;> (ext; simp))

/-- Integrability of the derivative integrand. -/
theorem integrable_comp_fderiv_sub_measure (Φ : E → H) {V : Set E} (hV : IsOpen V)
    (hΦ : ContDiffOn ℝ 1 Φ V) {μ : Measure E} [IsFiniteMeasure μ] {K : Set E}
    (hK : IsCompact K) (hμK : μ Kᶜ = 0) {A : E → H →L[ℝ] G} (hAm : AEStronglyMeasurable A μ)
    {MA : ℝ} (hAb : ∀ y, ‖A y‖ ≤ MA) {x : E} (hx : ∀ y ∈ K, x - y ∈ V) :
    Integrable (fun y => (A y).comp (fderiv ℝ Φ (x - y))) μ := by
  have hDΦ : ContinuousOn (fderiv ℝ Φ) V := hΦ.continuousOn_fderiv_of_isOpen hV le_rfl
  have hS : IsCompact ((fun y => x - y) '' K) := hK.image (continuous_const.sub continuous_id)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    (hDΦ.mono (by rintro _ ⟨y, hy, rfl⟩; exact hx y hy))
  have h1 : AEStronglyMeasurable (fun y => fderiv ℝ Φ (x - y)) μ :=
    aestronglyMeasurable_of_continuousOn_carrier hK hμK
      (hDΦ.comp (continuousOn_const.sub continuousOn_id) fun y hy => hx y hy)
  refine Integrable.of_bound
    ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := H) (G := G)).continuous
      |>.comp_aestronglyMeasurable (hAm.prodMk h1))
    (MA * M) ?_
  filter_upwards [ae_mem_of_measure_compl hμK] with y hy
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hAb y) (hM _ (mem_image_of_mem _ hy)) (norm_nonneg _)
      ((norm_nonneg _).trans (hAb y)))

/-- **Smoothness of integrals against a compactly carried finite measure.** -/
theorem contDiffOn_nat_integral_comp_sub_measure (n : ℕ) :
    ∀ {H G : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G]
      [NormedSpace ℝ G] (Φ : E → H) {V : Set E}, IsOpen V → ContDiffOn ℝ ∞ Φ V →
      ∀ {μ : Measure E} [IsFiniteMeasure μ] {K : Set E}, IsCompact K → μ Kᶜ = 0 →
      ∀ {A : E → H →L[ℝ] G}, AEStronglyMeasurable A μ → ∀ {MA : ℝ}, (∀ y, ‖A y‖ ≤ MA) →
      ∀ {U : Set E}, IsOpen U → (∀ x ∈ U, ∀ y ∈ K, x - y ∈ V) →
      ContDiffOn ℝ n (fun x => ∫ y, A y (Φ (x - y)) ∂μ) U := by
  induction n with
  | zero =>
    intro H G _ _ _ _ Φ V hV hΦ μ _ K hK hμK A hAm MA hAb U hU hUV
    simp only [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    exact (hasFDerivAt_integral_comp_sub_measure Φ hV (hΦ.of_le (by simp)) hK hμK hAm hAb
      (hUV x hx)).continuousAt.continuousWithinAt
  | succ n ih =>
    intro H G _ _ _ _ Φ V hV hΦ μ _ K hK hμK A hAm MA hAb U hU hUV
    have hd (x : E) (hx : x ∈ U) := hasFDerivAt_integral_comp_sub_measure Φ hV
      (hΦ.of_le (by simp)) hK hμK hAm hAb (hUV x hx)
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hA' : AEStronglyMeasurable (fun y => ContinuousLinearMap.compL ℝ E H G (A y)) μ :=
      (ContinuousLinearMap.compL ℝ E H G).continuous.comp_aestronglyMeasurable hAm
    have hAb' : ∀ y, ‖ContinuousLinearMap.compL ℝ E H G (A y)‖ ≤ MA := fun y =>
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        fun f => ContinuousLinearMap.opNorm_comp_le (A y) f).trans (hAb y)
    have key := ih (fderiv ℝ Φ) hV (hΦ.fderiv_of_isOpen hV (by simp)) hK hμK hA' hAb' hU hUV
    refine key.congr (fun x hx => ?_)
    rw [(hd x hx).fderiv]
    rfl

end General

/-! ## Divergence-free currents and the cut-off argument -/

/-- **`div J = 0` in the sense of distributions** for `J = j μ`. -/
def DivFreeCurrent (μ : Measure Space) (j : Space → Space) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ y, ⟪∇ φ y, j y⟫ ∂μ = 0

theorem fderiv_apply_eq_inner' {f : Space → ℝ} (x v : Space) :
    fderiv ℝ f x v = ⟪∇ f x, v⟫ := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- **The cut-off argument.** If `div J = 0` and `f` is smooth on an open neighbourhood of the
compact carrier `K`, then `∫ Df(y) j(y) dμ = 0`. -/
theorem integral_fderiv_current_eq_zero {μ : Measure Space} {j : Space → Space}
    (hdiv : DivFreeCurrent μ j) {K : Set Space} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    {U : Set Space} (hU : IsOpen U) (hKU : K ⊆ U) {f : Space → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) : ∫ y, fderiv ℝ f y (j y) ∂μ = 0 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ, hχ, -, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening : IsOpen (thickening δ K))
    (isClosed_cthickening : IsClosed (cthickening (δ / 2) K))
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hts : tsupport χ ⊆ cthickening δ K := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening δ K
  have hcs : HasCompactSupport χ :=
    IsCompact.of_isClosed_subset hK.cthickening (isClosed_tsupport χ) hts
  set φ : Space → ℝ := fun y => χ y * f y with hφ
  have hφs : ContDiff ℝ ∞ φ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hy))
    · have hy' : y ∉ tsupport χ := fun h => hy (hδU (hts h))
      have h0 : φ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy'] with z hz
        simp [hφ, hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hφc : HasCompactSupport φ := hcs.mul_right
  have h := hdiv φ hφs hφc
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_of_measure_compl hμK] with y hy
  have hev : φ =ᶠ[𝓝 y] f := by
    have hn : thickening (δ / 2) K ∈ 𝓝 y :=
      isOpen_thickening.mem_nhds (self_subset_thickening (half_pos hδ) K hy)
    filter_upwards [hn] with z hz
    have : χ z = 1 := (h1 z).mp (thickening_subset_cthickening _ _ hz)
    simp [hφ, this]
  rw [← fderiv_apply_eq_inner', hev.fderiv_eq]

/-! ## The Biot–Savart field of a current measure -/

/-- **The Biot–Savart field** of `J = j μ`: `B x = (4π)⁻¹ ∫ j(y) × (x − y) / |x − y|³ dμ(y)`. -/
def biotSavartMeasure (μ : Measure Space) (j : Space → Space) (x : Space) : Space :=
  (4 * Real.pi)⁻¹ • ∫ y, cross (j y) (inverseCube (x - y)) ∂μ

section BiotSavart

variable {μ : Measure Space} [IsFiniteMeasure μ] {j : Space → Space} {K : Set Space}
  {Mj : ℝ}

theorem sub_ne_zero_of_notMem {x y : Space} (hx : x ∈ Kᶜ) (hy : y ∈ K) : x - y ≠ 0 :=
  sub_ne_zero.mpr fun h => hx (h ▸ hy)

omit [IsFiniteMeasure μ] in
theorem aestronglyMeasurable_crossBilinear (hj : AEStronglyMeasurable j μ) :
    AEStronglyMeasurable (fun y => crossBilinear (j y)) μ :=
  crossBilinear.continuous.comp_aestronglyMeasurable hj

theorem norm_crossBilinear_le (hjb : ∀ y, ‖j y‖ ≤ Mj) (y : Space) :
    ‖crossBilinear (j y)‖ ≤ Mj :=
  (crossBilinear_norm _).trans (hjb y)

/-- **The Biot–Savart field is `C^∞` off the carrier.** -/
theorem contDiffOn_biotSavartMeasure (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hj : AEStronglyMeasurable j μ) (hjb : ∀ y, ‖j y‖ ≤ Mj) :
    ContDiffOn ℝ ∞ (biotSavartMeasure μ j) Kᶜ := by
  have h := contDiffOn_infty.mpr fun n => contDiffOn_nat_integral_comp_sub_measure n inverseCube
    isOpen_ne inverseCube_contDiffOn hK hμK (aestronglyMeasurable_crossBilinear hj)
    (norm_crossBilinear_le hjb) hK.isClosed.isOpen_compl
    (fun x hx y hy => sub_ne_zero_of_notMem hx hy)
  exact h.const_smul (4 * Real.pi)⁻¹

theorem hasFDerivAt_biotSavartMeasure (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hj : AEStronglyMeasurable j μ) (hjb : ∀ y, ‖j y‖ ≤ Mj) {x : Space} (hx : x ∈ Kᶜ) :
    HasFDerivAt (biotSavartMeasure μ j)
      ((4 * Real.pi)⁻¹ • ∫ y, (crossBilinear (j y)).comp (fderiv ℝ inverseCube (x - y)) ∂μ)
      x := by
  convert (hasFDerivAt_integral_comp_sub_measure inverseCube isOpen_ne
    (inverseCube_contDiffOn.of_le (by simp)) hK hμK (aestronglyMeasurable_crossBilinear hj)
    (norm_crossBilinear_le hjb) (fun y hy => sub_ne_zero_of_notMem hx hy)).const_smul
      (4 * Real.pi)⁻¹ using 1
  funext z
  rfl

theorem integrable_biotSavart_deriv (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hj : AEStronglyMeasurable j μ) (hjb : ∀ y, ‖j y‖ ≤ Mj) {x : Space} (hx : x ∈ Kᶜ) :
    Integrable (fun y => (crossBilinear (j y)).comp (fderiv ℝ inverseCube (x - y))) μ :=
  integrable_comp_fderiv_sub_measure inverseCube isOpen_ne
    (inverseCube_contDiffOn.of_le (by simp)) hK hμK (aestronglyMeasurable_crossBilinear hj)
    (norm_crossBilinear_le hjb) (fun y hy => sub_ne_zero_of_notMem hx hy)

/-- **Gauss law**: the Biot–Savart field is divergence-free off the carrier. -/
theorem fieldDiv_biotSavartMeasure (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hj : AEStronglyMeasurable j μ) (hjb : ∀ y, ‖j y‖ ≤ Mj) {x : Space} (hx : x ∈ Kᶜ) :
    Vacuum.fieldDiv (biotSavartMeasure μ j) x = 0 := by
  rw [Vacuum.fieldDiv, Forms.divOp_eq_divergence,
    (hasFDerivAt_biotSavartMeasure hK hμK hj hjb hx).fderiv, divergence, map_smul,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_biotSavart_deriv hK hμK hj hjb hx)]
  rw [integral_eq_zero_of_ae, smul_zero]
  filter_upwards [ae_mem_of_measure_compl hμK] with y hy
  exact divergence_cross_inverseCube _ (sub_ne_zero_of_notMem hx hy)

/-- The integrable function `y ↦ M(x − y) j(y)`. -/
theorem integrable_fderiv_inverseCube_apply (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hj : AEStronglyMeasurable j μ) (hjb : ∀ y, ‖j y‖ ≤ Mj) {x : Space} (hx : x ∈ Kᶜ) :
    Integrable (fun y => fderiv ℝ inverseCube (x - y) (j y)) μ := by
  have h := (curlCLM.integrable_comp (integrable_biotSavart_deriv hK hμK hj hjb hx)).neg
  refine h.congr ?_
  filter_upwards [ae_mem_of_measure_compl hμK] with y hy
  change -curl _ = _
  rw [curl_cross_inverseCube _ (sub_ne_zero_of_notMem hx hy), neg_neg]

/-- **Ampère's law in vacuum**: if `div J = 0`, the Biot–Savart field is curl-free off the
carrier. -/
theorem fieldCurl_biotSavartMeasure (hdiv : DivFreeCurrent μ j) (hK : IsCompact K)
    (hμK : μ Kᶜ = 0) (hj : AEStronglyMeasurable j μ) (hjb : ∀ y, ‖j y‖ ≤ Mj) {x : Space}
    (hx : x ∈ Kᶜ) : Vacuum.fieldCurl (biotSavartMeasure μ j) x = 0 := by
  rw [Vacuum.fieldCurl, Forms.curlOp_eq_curl,
    (hasFDerivAt_biotSavartMeasure hK hμK hj hjb hx).fderiv, curl, map_smul,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_biotSavart_deriv hK hμK hj hjb hx)]
  have hint := integrable_fderiv_inverseCube_apply hK hμK hj hjb hx
  have hcongr : ∫ y, curlCLM ((crossBilinear (j y)).comp (fderiv ℝ inverseCube (x - y))) ∂μ =
      -∫ y, fderiv ℝ inverseCube (x - y) (j y) ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_of_measure_compl hμK] with y hy
    exact curl_cross_inverseCube _ (sub_ne_zero_of_notMem hx hy)
  -- the integral of `M(x − y) j(y)` vanishes
  have hzero : ∫ y, fderiv ℝ inverseCube (x - y) (j y) ∂μ = 0 := by
    have hw : ∀ w : Space, ⟪w, ∫ y, fderiv ℝ inverseCube (x - y) (j y) ∂μ⟫ = 0 := by
      intro w
      rw [← integral_inner hint]
      set f : Space → ℝ := fun y => ⟪w, inverseCube (x - y)⟫ with hf
      have hU : IsOpen ({x}ᶜ : Set Space) := isOpen_compl_singleton
      have hKU : K ⊆ {x}ᶜ := fun y hy hyx => hx (hyx ▸ hy)
      have hfs : ContDiffOn ℝ ∞ f {x}ᶜ := by
        have h1 : ContDiffOn ℝ ∞ (fun y : Space => inverseCube (x - y)) {x}ᶜ :=
          inverseCube_contDiffOn.comp (contDiff_const.sub contDiff_id).contDiffOn
            fun y hy => sub_ne_zero.mpr fun h => hy (h ▸ rfl)
        exact (innerSL ℝ w).contDiff.comp_contDiffOn h1
      have hfd : ∀ y, y ≠ x → ∀ v, fderiv ℝ f y v = -⟪w, fderiv ℝ inverseCube (x - y) v⟫ := by
        intro y hyx v
        have hr : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
        have hd : HasFDerivAt inverseCube (fderiv ℝ inverseCube (x - y)) (x - y) :=
          (inverseCube_derivative hr).differentiableAt.hasFDerivAt
        have h2 := (innerSL ℝ w).hasFDerivAt.comp y
          (hd.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
        have h3 : HasFDerivAt f ((innerSL ℝ w).comp ((fderiv ℝ inverseCube (x - y)).comp
            (0 - ContinuousLinearMap.id ℝ Space))) y := h2
        rw [h3.fderiv]
        simp [innerSL_apply_apply]
      have h0 := integral_fderiv_current_eq_zero hdiv hK hμK hU hKU hfs
      calc ∫ y, ⟪w, fderiv ℝ inverseCube (x - y) (j y)⟫ ∂μ
          = ∫ y, -fderiv ℝ f y (j y) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_mem_of_measure_compl hμK] with y hy
            rw [hfd y (fun h => hx (h ▸ hy)), neg_neg]
        _ = 0 := by rw [integral_neg, h0, neg_zero]
    exact inner_self_eq_zero.mp (hw _)
  rw [hcongr, hzero, neg_zero, smul_zero]

/-- **The Biot–Savart field of a divergence-free compactly carried current is a vacuum field
off the carrier** (paper, Proposition [currents], first part). -/
theorem vacuumField_biotSavartMeasure (hdiv : DivFreeCurrent μ j) (hK : IsCompact K)
    (hμK : μ Kᶜ = 0) (hj : AEStronglyMeasurable j μ) (hjb : ∀ y, ‖j y‖ ≤ Mj) :
    Vacuum.VacuumField Kᶜ (biotSavartMeasure μ j) :=
  ⟨hK.isClosed.isOpen_compl, (contDiffOn_biotSavartMeasure hK hμK hj hjb).of_le (by simp),
    fun _ hx => fieldDiv_biotSavartMeasure hK hμK hj hjb hx,
    fun _ hx => fieldCurl_biotSavartMeasure hdiv hK hμK hj hjb hx⟩

/-- **The total current vanishes**: `∫ dJ = 0` when `div J = 0`. -/
theorem integral_current_eq_zero (hdiv : DivFreeCurrent μ j) (hK : IsCompact K)
    (hμK : μ Kᶜ = 0) (hj : AEStronglyMeasurable j μ) (hjb : ∀ y, ‖j y‖ ≤ Mj) :
    ∫ y, j y ∂μ = 0 := by
  have hint : Integrable j μ := Integrable.of_bound hj Mj (ae_of_all _ hjb)
  have hw : ∀ w : Space, ⟪w, ∫ y, j y ∂μ⟫ = 0 := by
    intro w
    rw [← integral_inner hint]
    have h0 := integral_fderiv_current_eq_zero (f := ⇑(innerSL ℝ w)) hdiv hK hμK isOpen_univ
      (subset_univ K) ((innerSL ℝ w).contDiff.contDiffOn (s := univ))
    simp only [ContinuousLinearMap.fderiv, innerSL_apply_apply] at h0
    exact h0
  exact inner_self_eq_zero.mp (hw _)

/-- **Decay `O(|x|⁻³)`** (paper, Proposition [currents], second part), in the form used by the
exterior rigidity theorem, with the exterior region contained in the complement of the
carrier. -/
theorem biotSavartMeasure_decay (hdiv : DivFreeCurrent μ j) (hK : IsCompact K)
    (hμK : μ Kᶜ = 0) (hj : AEStronglyMeasurable j μ) (hjb : ∀ y, ‖j y‖ ≤ Mj) :
    ∃ R C : ℝ, 0 < R ∧ {x : Space | R < ‖x‖} ⊆ Kᶜ ∧
      ∀ x : Space, R < ‖x‖ → ‖biotSavartMeasure μ j x‖ ≤ C * ‖x‖ ^ (-3 : ℝ) := by
  obtain ⟨ρ₀, hρ₀⟩ := hK.isBounded.subset_closedBall 0
  set ρ := max ρ₀ 1 with hρ
  have hρpos : 0 < ρ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKρ : ∀ y ∈ K, ‖y‖ ≤ ρ := fun y hy => by
    have := hρ₀ hy
    rw [mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hMj : 0 ≤ Mj := (norm_nonneg _).trans (hjb 0)
  have hjint : Integrable j μ := Integrable.of_bound hj Mj (ae_of_all _ hjb)
  have hJ0 := integral_current_eq_zero hdiv hK hμK hj hjb
  refine ⟨2 * ρ, (4 * Real.pi)⁻¹ * (Mj * (32 * ρ)) * μ.real univ, by positivity, ?_, ?_⟩
  · intro x hx hxK
    have := hKρ x hxK
    have hx' : 2 * ρ < ‖x‖ := hx
    linarith
  intro x hx
  have hxpos : 0 < ‖x‖ := lt_trans (by positivity) hx
  have hxK : x ∈ Kᶜ := fun hxK => by have := hKρ x hxK; linarith
  -- the integrand and its value at the source `0`
  have hf : Integrable (fun y => cross (j y) (inverseCube (x - y))) μ := by
    have hc : ContinuousOn (fun y : Space => inverseCube (x - y)) K :=
      (inverseCube_contDiffOn.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun y hy => sub_ne_zero_of_notMem hxK hy)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
    have hm : AEStronglyMeasurable (fun y => cross (j y) (inverseCube (x - y))) μ :=
      crossBilinear.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
        (hj.prodMk (aestronglyMeasurable_of_continuousOn_carrier hK hμK hc))
    refine Integrable.of_bound hm (Mj * M) ?_
    filter_upwards [ae_mem_of_measure_compl hμK] with y hy
    exact (norm_cross_le _ _).trans
      (mul_le_mul (hjb y) (hM y hy) (norm_nonneg _) hMj)
  have hg : Integrable (fun y => cross (j y) (inverseCube x)) μ :=
    (crossBilinear.flip (inverseCube x)).integrable_comp hjint
  have hg0 : ∫ y, cross (j y) (inverseCube x) ∂μ = 0 := by
    have := (crossBilinear.flip (inverseCube x)).integral_comp_comm hjint
    simp only [ContinuousLinearMap.flip_apply, crossBilinear_apply] at this
    rw [this, hJ0]
    simp [cross]
  have hdiff : ∫ y, cross (j y) (inverseCube (x - y)) ∂μ =
      ∫ y, cross (j y) (inverseCube (x - y) - inverseCube x) ∂μ := by
    have e : (fun y => cross (j y) (inverseCube (x - y) - inverseCube x)) =
        fun y => cross (j y) (inverseCube (x - y)) - cross (j y) (inverseCube x) := by
      funext y
      simp only [← crossBilinear_apply, map_sub]
    rw [e, integral_sub hf hg, hg0, sub_zero]
  -- the pointwise bound
  have hd : 0 < ‖x‖ / 2 := by positivity
  have hpt : ∀ y ∈ K, ‖cross (j y) (inverseCube (x - y) - inverseCube x)‖ ≤
      Mj * (32 * ρ) * (‖x‖ ^ 3)⁻¹ := by
    intro y hy
    have hyρ := hKρ y hy
    have hsep : ∀ z ∈ closedBall x ρ, ‖x‖ / 2 ≤ ‖z - 0‖ := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have := norm_sub_norm_le x z
      rw [norm_sub_rev] at hz
      rw [sub_zero]
      have h3 : ‖x - z‖ = ‖z - x‖ := norm_sub_rev _ _
      linarith
    have hmem1 : x - y ∈ closedBall x ρ := by
      rw [mem_closedBall, dist_eq_norm]
      simpa using hyρ
    have hmem2 : x ∈ closedBall x ρ := mem_closedBall_self hρpos.le
    have hb := inverseCube_difference 0 (convex_closedBall x ρ) hd hsep hmem1 hmem2
    simp only [sub_zero, sub_sub_cancel_left, norm_neg] at hb
    calc ‖cross (j y) (inverseCube (x - y) - inverseCube x)‖
        ≤ ‖j y‖ * ‖inverseCube (x - y) - inverseCube x‖ := norm_cross_le _ _
      _ ≤ Mj * (4 / (‖x‖ / 2) ^ 3 * ‖y‖) := mul_le_mul (hjb y) hb (norm_nonneg _) hMj
      _ ≤ Mj * (4 / (‖x‖ / 2) ^ 3 * ρ) := by gcongr
      _ = Mj * (32 * ρ) * (‖x‖ ^ 3)⁻¹ := by field_simp; ring
  have hbound : ‖∫ y, cross (j y) (inverseCube (x - y)) ∂μ‖ ≤
      Mj * (32 * ρ) * (‖x‖ ^ 3)⁻¹ * μ.real univ := by
    rw [hdiff]
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [ae_mem_of_measure_compl hμK] with y hy
    exact hpt y hy
  rw [show ‖x‖ ^ (-3 : ℝ) = (‖x‖ ^ 3)⁻¹ by rw [Real.rpow_neg hxpos.le]; norm_cast,
    biotSavartMeasure, norm_smul]
  rw [norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
  calc (4 * Real.pi)⁻¹ * ‖∫ y, cross (j y) (inverseCube (x - y)) ∂μ‖
      ≤ (4 * Real.pi)⁻¹ * (Mj * (32 * ρ) * (‖x‖ ^ 3)⁻¹ * μ.real univ) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

end BiotSavart

/-! ## Integrable current densities -/

section Density

open scoped NNReal ENNReal

theorem norm_smul_unit (v : Space) : ‖v‖ • (‖v‖⁻¹ • v) = v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

theorem norm_unit_le (v : Space) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

variable {j : Space → Space} {K : Set Space}

/-- Integrals against `|j| dx` of `F (j / |j|)`, `F` linear, are integrals of `F j`. -/
theorem integral_withDensity_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hjm : Measurable j) (F : Space → Space →L[ℝ] E) :
    ∫ y, F y (‖j y‖⁻¹ • j y) ∂(volume.withDensity fun y => (‖j y‖₊ : ℝ≥0∞)) =
      ∫ y, F y (j y) := by
  rw [integral_withDensity_eq_integral_smul hjm.nnNorm]
  congr 1
  funext y
  rw [NNReal.smul_def, coe_nnNorm, ← map_smul, norm_smul_unit]

/-- **Integrable current densities** (paper, Proposition [currents], last sentence). For a
measurable integrable current density `j` vanishing off a compact set `K` with `div j = 0` in
the sense of distributions, the Biot–Savart field `B x = (4π)⁻¹ ∫ j(y) × (x − y)/|x − y|³ dy`
is a vacuum field on `Kᶜ` and is `O(|x|⁻³)` at infinity. -/
theorem vacuumField_biotSavart_density (hjm : Measurable j) (hji : Integrable j)
    (hK : IsCompact K) (hjK : ∀ y ∉ K, j y = 0) (hdiv : DivFreeCurrent volume j) :
    Vacuum.VacuumField Kᶜ (biotSavartMeasure volume j) ∧
      ∃ R C : ℝ, 0 < R ∧ {x : Space | R < ‖x‖} ⊆ Kᶜ ∧
        ∀ x : Space, R < ‖x‖ → ‖biotSavartMeasure volume j x‖ ≤ C * ‖x‖ ^ (-3 : ℝ) := by
  set μ := volume.withDensity fun y => (‖j y‖₊ : ℝ≥0∞) with hμ
  set u : Space → Space := fun y => ‖j y‖⁻¹ • j y with hu
  have hfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity ?_
    have := hji.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at this
    simpa [eNorm_eq_nnNorm] using this.ne
  have hμK : μ Kᶜ = 0 := by
    rw [hμ, withDensity_apply _ hK.isClosed.measurableSet.compl]
    rw [setLIntegral_congr_fun₀ hK.isClosed.measurableSet.compl.nullMeasurableSet
      (g := fun _ => 0) (fun y hy => by simp [hjK y hy])]
    simp
  have hum : AEStronglyMeasurable u μ :=
    ((hjm.norm.inv).smul hjm).aestronglyMeasurable
  have hub : ∀ y, ‖u y‖ ≤ 1 := fun y => norm_unit_le _
  have hB : biotSavartMeasure volume j = biotSavartMeasure μ u := by
    funext x
    rw [biotSavartMeasure, biotSavartMeasure]
    congr 1
    exact (integral_withDensity_unit hjm
      (fun y => crossBilinear.flip (inverseCube (x - y)))).symm
  have hdiv' : DivFreeCurrent μ u := by
    intro φ hφ hφc
    rw [← hdiv φ hφ hφc]
    exact integral_withDensity_unit hjm (fun y => innerSL ℝ (∇ φ y))
  rw [hB]
  exact ⟨vacuumField_biotSavartMeasure hdiv' hK hμK hum hub,
    biotSavartMeasure_decay hdiv' hK hμK hum hub⟩

end Density

end PlasmaLean.Fields
