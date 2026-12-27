/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.CurrentMeasure
public import PlasmaLean.Theory.Fields.CircularLoopQS
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Proposition [currents] through the vector potential (the paper's proof)

Source: the paper, Proposition [currents] and its proof. With `G(z) = 1/(4π|z|)`,
`A(x) = ∫ G(x - y) J(y) dy` and `B = curl A`:

1. off the support of `J` one may differentiate under the integral, and `ΔA = 0` there;
2. `div_y (G(x - y) J(y)) = -∇_x G(x - y) · J(y)` since `div J = 0`; integrating, `div A = 0`,
   hence `curl B = ∇ div A - ΔA = 0` and `div B = 0`;
3. multiplying the same identity by `y_i` and integrating by parts,
   `A_i(x) = ∫ y_i ∇_x G(x - y) · J(y) dy`;
4. differentiating once more brings in `D²G`, homogeneous of degree `-3`; for `|x| > 2R` this
   gives `|∇A(x)| ≤ C |x|⁻³ ∫ |y| |J(y)| dy`, hence `B = O(|x|⁻³)`.

We follow this route for a current `J = j μ` carried by a compact set `K` (`j` bounded
measurable, `μ` finite), which contains the paper's case `μ = volume` restricted to the support
of a compactly supported `C¹` density (`currents_density`). Here `∇G = -(4π)⁻¹ r/|r|³`, so
`D²G = -(4π)⁻¹ D(r/|r|³)` and the bound `|D(r/|r|³)| ≤ 4/|r|³` (`inverseCube_derivative_bound`)
is the degree `-3` estimate. Symmetry of `D²A` and `ΔA = 0` are read off from the kernel
(`fderiv_inverseCube_symm`, `divergence_inverseCube`).

* `hasFDerivAt_vecPot`, `contDiffOn_vecPot`: step 1 (differentiation under the integral);
* `divergence_fderiv_vecPot`: step 2, `div A = 0` (first integration by parts);
* `fieldDiv_curl_vecPot`, `fieldCurl_curl_vecPot`: `div B = 0`, and `curl B = ∇ div A - ΔA = 0`;
* `vecPot_eq_moment`: step 3 (second integration by parts);
* `norm_fderiv_vecPot_le`, `curl_vecPot_decay`: step 4;
* `curl_vecPot_eq_biotSavart`: `curl A` is the Biot–Savart field;
* `currents_density`: the proposition for a compactly supported `C¹` density with `div J = 0`.
-/

open scoped RealInnerProductSpace Gradient Topology ContDiff
open Set MeasureTheory Filter Metric

public section
noncomputable section

namespace PlasmaLean.Fields.Potential

open PlasmaLean.Fields PlasmaLean.Fields.Loop ContinuousLinearMap

/-! ## The kernels -/

/-- `c ↦ c v`. -/
@[expose] def S0 (v : Space) : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight v

/-- `w ↦ (u ↦ ⟪w, u⟫ v)`. -/
@[expose] def S1 (v : Space) : Space →L[ℝ] Space →L[ℝ] Space :=
  ((smulRightL ℝ ℝ ℝ Space Space).flip v).comp (innerSL ℝ)

/-- `w ↦ ⟪w, v⟫ y`. -/
@[expose] def S2 (v y : Space) : Space →L[ℝ] Space := (innerSL ℝ v).smulRight y

@[simp] theorem S0_apply (v : Space) (c : ℝ) : S0 v c = c • v := rfl

@[simp] theorem S1_apply (v w u : Space) : S1 v w u = ⟪w, u⟫ • v := rfl

@[simp] theorem S2_apply (v y w : Space) : S2 v y w = ⟪v, w⟫ • y := rfl

theorem norm_S0_le (v : Space) : ‖S0 v‖ ≤ ‖v‖ := by
  rw [S0, norm_smulRight_apply]
  exact mul_le_of_le_one_left (norm_nonneg _) norm_id_le

theorem norm_S1_le (v : Space) : ‖S1 v‖ ≤ ‖v‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  refine opNorm_le_bound _ (by positivity) fun u => ?_
  rw [S1_apply, norm_smul, Real.norm_eq_abs]
  calc |⟪w, u⟫| * ‖v‖ ≤ ‖w‖ * ‖u‖ * ‖v‖ := by
        gcongr; exact abs_real_inner_le_norm w u
    _ = ‖v‖ * ‖w‖ * ‖u‖ := by ring

theorem norm_S2_le (v y : Space) : ‖S2 v y‖ ≤ ‖v‖ * ‖y‖ := by
  rw [S2, norm_smulRight_apply, innerSL_apply_norm]

theorem continuous_S0 : Continuous S0 :=
  (smulRightL ℝ ℝ ℝ ℝ Space (ContinuousLinearMap.id ℝ ℝ)).continuous

theorem continuous_S1 : Continuous S1 :=
  (continuous_id.clm_comp continuous_const).comp (smulRightL ℝ ℝ ℝ Space Space).flip.continuous

theorem continuous_S2 : Continuous fun p : Space × Space => S2 p.1 p.2 :=
  (smulRightL ℝ ℝ ℝ Space Space).continuous₂.comp
    (((innerSL ℝ).continuous.comp continuous_fst).prodMk continuous_snd)

/-- The Newton kernel `|r|⁻¹`. -/
@[expose] def G0 (r : Space) : ℝ := ‖r‖⁻¹

theorem contDiffOn_G0 : ContDiffOn ℝ ∞ G0 {r | r ≠ 0} := fun _ hr =>
  ((contDiffAt_norm ℝ hr).inv (norm_ne_zero_iff.mpr hr)).contDiffWithinAt

theorem fderiv_G0 {r : Space} (hr : r ≠ 0) : fderiv ℝ G0 r = -innerSL ℝ (inverseCube r) := by
  ext v
  change fderiv ℝ (fun r : Space => ‖r‖⁻¹) r v = _
  rw [fderiv_invNorm_apply hr, inner_neg_left]
  rfl

/-- `y ↦ |x - y|⁻¹` has derivative `⟪(x - y)/|x - y|³, ·⟫`. -/
theorem hasFDerivAt_G0_sub {x y : Space} (h : x - y ≠ 0) :
    HasFDerivAt (fun y => G0 (x - y)) (innerSL ℝ (inverseCube (x - y))) y := by
  have hG : HasFDerivAt G0 (fderiv ℝ G0 (x - y)) (x - y) :=
    ((contDiffOn_G0.contDiffAt (isOpen_ne.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt (fun y : Space => x - y) (-ContinuousLinearMap.id ℝ Space) y :=
    (hasFDerivAt_id y).const_sub x
  refine (hG.comp y hs).congr_fderiv ?_
  rw [fderiv_G0 h]
  ext v
  simp

theorem fieldCurl_eq_curlCLM (A : Space → Space) :
    Vacuum.fieldCurl A = fun z => curlCLM (fderiv ℝ A z) := funext fun z => by
  rw [Vacuum.fieldCurl, Forms.curlOp_eq_curl]; rfl

theorem curlCLM_eq_curl (L : Space →L[ℝ] Space) : curlCLM L = curl L := rfl

/-! ## The vector potential and its derivatives off the carrier -/

variable {μ : Measure Space} [IsFiniteMeasure μ] {j : Space → Space} {K : Set Space} {Mj : ℝ}

/-- **The vector potential** `A(x) = (4π)⁻¹ ∫ j(y) / |x - y| dμ(y)`. -/
@[expose] def vecPot (μ : Measure Space) (j : Space → Space) (x : Space) : Space :=
  (4 * Real.pi)⁻¹ • ∫ y, ‖x - y‖⁻¹ • j y ∂μ

omit [IsFiniteMeasure μ] in
theorem vecPot_eq (x : Space) :
    vecPot μ j x = (4 * Real.pi)⁻¹ • ∫ y, S0 (j y) (G0 (x - y)) ∂μ := rfl

section Carrier

variable (hK : IsCompact K) (hμK : μ Kᶜ = 0) (hj : AEStronglyMeasurable j μ)
  (hjb : ∀ y, ‖j y‖ ≤ Mj)
include hK hμK hj hjb


/-- **Step 1: differentiation under the integral.** Off the carrier,
`DA(x) = -(4π)⁻¹ ∫ ⟪(x - y)/|x - y|³, ·⟫ j(y) dμ`. -/
theorem hasFDerivAt_vecPot {x : Space} (hx : x ∈ Kᶜ) :
    HasFDerivAt (vecPot μ j)
      (-(4 * Real.pi)⁻¹ • ∫ y, S1 (j y) (inverseCube (x - y)) ∂μ) x := by
  have h := hasFDerivAt_integral_comp_sub_measure G0 isOpen_ne (contDiffOn_G0.of_le (by simp))
    hK hμK (continuous_S0.comp_aestronglyMeasurable hj)
    (fun y => (norm_S0_le _).trans (hjb y)) (fun y hy => sub_ne_zero_of_notMem hx hy)
  have e : ∫ y, (S0 (j y)).comp (fderiv ℝ G0 (x - y)) ∂μ =
      -∫ y, S1 (j y) (inverseCube (x - y)) ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_of_measure_compl hμK] with y hy
    rw [fderiv_G0 (sub_ne_zero_of_notMem hx hy)]
    ext u
    simp
  rw [e] at h
  have := h.const_smul (4 * Real.pi)⁻¹
  rwa [smul_neg, ← neg_smul] at this

theorem integrable_S1 {x : Space} (hx : x ∈ Kᶜ) :
    Integrable (fun y => S1 (j y) (inverseCube (x - y))) μ := by
  have hc : ContinuousOn (fun y : Space => inverseCube (x - y)) K :=
    inverseCube_contDiffOn.continuousOn.comp (continuousOn_const.sub continuousOn_id)
      fun y hy => sub_ne_zero_of_notMem hx hy
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine Integrable.of_bound (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    ((continuous_S1.comp_aestronglyMeasurable hj).prodMk
      (aestronglyMeasurable_of_continuousOn_carrier hK hμK hc))) (Mj * M) ?_
  filter_upwards [ae_mem_of_measure_compl hμK] with y hy
  exact (le_opNorm _ _).trans (mul_le_mul ((norm_S1_le _).trans (hjb y)) (hM y hy)
    (norm_nonneg _) ((norm_nonneg _).trans (hjb y)))

/-- `A` is smooth off the carrier. -/
theorem contDiffOn_vecPot (n : ℕ) : ContDiffOn ℝ n (vecPot μ j) Kᶜ := by
  have h := contDiffOn_nat_integral_comp_sub_measure n G0 isOpen_ne contDiffOn_G0 hK hμK
    (continuous_S0.comp_aestronglyMeasurable hj) (fun y => (norm_S0_le _).trans (hjb y))
    hK.isClosed.isOpen_compl fun x hx y hy => sub_ne_zero_of_notMem hx hy
  exact h.const_smul _

/-- **The second derivative**: `D²A(x) = -(4π)⁻¹ ∫ ⟪M(x - y) ·, ·⟫ j(y) dμ` with
`M = D(r/|r|³)`. -/
theorem hasFDerivAt_fderiv_vecPot {x : Space} (hx : x ∈ Kᶜ) :
    HasFDerivAt (fderiv ℝ (vecPot μ j))
      (-(4 * Real.pi)⁻¹ • ∫ y, (S1 (j y)).comp (fderiv ℝ inverseCube (x - y)) ∂μ) x := by
  have hU : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have h := hasFDerivAt_integral_comp_sub_measure inverseCube isOpen_ne
    (inverseCube_contDiffOn.of_le (by simp)) hK hμK
    (continuous_S1.comp_aestronglyMeasurable hj) (fun y => (norm_S1_le _).trans (hjb y))
    (fun y hy => sub_ne_zero_of_notMem hx hy)
  refine (h.const_smul (-(4 * Real.pi)⁻¹)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with z hz
  exact (hasFDerivAt_vecPot hK hμK hj hjb hz).fderiv

/-! ## Step 2: `div A = 0` (first integration by parts) -/

/-- **`div A = 0` off the carrier**: `div A(x) = -(4π)⁻¹ ∫ ⟪(x - y)/|x - y|³, j(y)⟫ dμ`, and
`⟪(x - y)/|x - y|³, j(y)⟫ = D_y |x - y|⁻¹ · j(y)` integrates to zero against a divergence-free
current. -/
theorem divergence_fderiv_vecPot (hdiv : DivFreeCurrent μ j) {x : Space} (hx : x ∈ Kᶜ) :
    divergence (fderiv ℝ (vecPot μ j) x) = 0 := by
  rw [(hasFDerivAt_vecPot hK hμK hj hjb hx).fderiv, divergence, map_smul,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_S1 hK hμK hj hjb hx)]
  have hU : IsOpen ({x}ᶜ : Set Space) := isOpen_compl_singleton
  have hKU : K ⊆ {x}ᶜ := fun y hy e => hx (e ▸ hy)
  have hf : ContDiffOn ℝ ∞ (fun y => G0 (x - y)) {x}ᶜ :=
    contDiffOn_G0.comp (contDiffOn_const.sub contDiffOn_id) fun y hy =>
      sub_ne_zero.mpr fun e => hy e.symm
  have h0 := integral_fderiv_current_eq_zero hdiv hK hμK hU hKU hf
  have e : ∫ y, divergenceCLM (S1 (j y) (inverseCube (x - y))) ∂μ =
      ∫ y, fderiv ℝ (fun y => G0 (x - y)) y (j y) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_of_measure_compl hμK] with y hy
    rw [(hasFDerivAt_G0_sub (sub_ne_zero_of_notMem hx hy)).fderiv]
    change divergence _ = _
    rw [divergence_apply]
    simp only [S1_apply, innerSL_apply_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, basis, PiLp.single_apply,
      ↓reduceIte, Fin.reduceEq, Fin.isValue]
    ring
  rw [e, h0, smul_zero]

/-! ## The second derivative: symmetry and `ΔA = 0` -/

/-- A linear functional of `D²A(x)` vanishes if it vanishes on the kernel `⟪M(x - y)·, ·⟫ j(y)`
for every `y` in the carrier. -/
theorem map_D2_eq_zero {x : Space} (hx : x ∈ Kᶜ)
    (Λ : (Space →L[ℝ] Space →L[ℝ] Space) →L[ℝ] Space)
    (hΛ : ∀ y ∈ K, Λ ((S1 (j y)).comp (fderiv ℝ inverseCube (x - y))) = 0) :
    Λ (fderiv ℝ (fderiv ℝ (vecPot μ j)) x) = 0 := by
  have hint := integrable_comp_fderiv_sub_measure inverseCube isOpen_ne
    (inverseCube_contDiffOn.of_le (by simp)) hK hμK
    (continuous_S1.comp_aestronglyMeasurable hj) (fun y => (norm_S1_le _).trans (hjb y))
    (fun y hy => sub_ne_zero_of_notMem hx hy)
  rw [(hasFDerivAt_fderiv_vecPot hK hμK hj hjb hx).fderiv, map_smul,
    ← Λ.integral_comp_comm hint, integral_eq_zero_of_ae, smul_zero]
  filter_upwards [ae_mem_of_measure_compl hμK] with y hy
  exact hΛ y hy

/-- Two linear functionals agree on `D²A(x)` if they agree on the kernel. -/
theorem map_D2_eq {x : Space} (hx : x ∈ Kᶜ)
    (Λ Λ' : (Space →L[ℝ] Space →L[ℝ] Space) →L[ℝ] Space)
    (hΛ : ∀ y ∈ K, Λ ((S1 (j y)).comp (fderiv ℝ inverseCube (x - y))) =
      Λ' ((S1 (j y)).comp (fderiv ℝ inverseCube (x - y)))) :
    Λ (fderiv ℝ (fderiv ℝ (vecPot μ j)) x) = Λ' (fderiv ℝ (fderiv ℝ (vecPot μ j)) x) := by
  have hint := integrable_comp_fderiv_sub_measure inverseCube isOpen_ne
    (inverseCube_contDiffOn.of_le (by simp)) hK hμK
    (continuous_S1.comp_aestronglyMeasurable hj) (fun y => (norm_S1_le _).trans (hjb y))
    (fun y hy => sub_ne_zero_of_notMem hx hy)
  rw [(hasFDerivAt_fderiv_vecPot hK hμK hj hjb hx).fderiv, map_smul, map_smul,
    ← Λ.integral_comp_comm hint, ← Λ'.integral_comp_comm hint]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_of_measure_compl hμK] with y hy
  exact hΛ y hy

/-- **`D²A(x)` is symmetric** (from the symmetry of `D(r/|r|³)`). -/
theorem D2_symm {x : Space} (hx : x ∈ Kᶜ) (u v : Space) :
    fderiv ℝ (fderiv ℝ (vecPot μ j)) x u v = fderiv ℝ (fderiv ℝ (vecPot μ j)) x v u :=
  map_D2_eq hK hμK hj hjb hx
    ((ContinuousLinearMap.apply ℝ Space v).comp (ContinuousLinearMap.apply ℝ _ u))
    ((ContinuousLinearMap.apply ℝ Space u).comp (ContinuousLinearMap.apply ℝ _ v))
    fun y hy => by
      simp only [coe_comp, Function.comp_apply, apply_apply, S1_apply]
      rw [fderiv_inverseCube_symm (sub_ne_zero_of_notMem hx hy), real_inner_comm]

/-- **`ΔA = 0` off the carrier** (from `div D(r/|r|³) = 0`, i.e. `ΔG = 0` off the origin). -/
theorem D2_laplacian {x : Space} (hx : x ∈ Kᶜ) :
    fderiv ℝ (fderiv ℝ (vecPot μ j)) x (basis 0) (basis 0) +
      fderiv ℝ (fderiv ℝ (vecPot μ j)) x (basis 1) (basis 1) +
      fderiv ℝ (fderiv ℝ (vecPot μ j)) x (basis 2) (basis 2) = 0 := by
  have h := map_D2_eq_zero hK hμK hj hjb hx
    ((ContinuousLinearMap.apply ℝ Space (basis 0)).comp (ContinuousLinearMap.apply ℝ _ (basis 0)) +
      (ContinuousLinearMap.apply ℝ Space (basis 1)).comp (ContinuousLinearMap.apply ℝ _ (basis 1)) +
      (ContinuousLinearMap.apply ℝ Space (basis 2)).comp (ContinuousLinearMap.apply ℝ _ (basis 2)))
    fun y hy => by
      have hd := divergence_inverseCube (sub_ne_zero_of_notMem hx hy)
      rw [divergence_apply] at hd
      simp only [add_apply, coe_comp, Function.comp_apply, apply_apply, S1_apply, ← add_smul]
      simp only [basis, EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hd ⊢
      rw [hd, zero_smul]
  simpa only [add_apply, coe_comp, Function.comp_apply, apply_apply] using h

/-! ## Step 2, continued: `div B = 0` and `curl B = ∇ div A - ΔA = 0` -/

theorem hasFDerivAt_fderiv_vecPot' {x : Space} (hx : x ∈ Kᶜ) :
    HasFDerivAt (fderiv ℝ (vecPot μ j)) (fderiv ℝ (fderiv ℝ (vecPot μ j)) x) x :=
  (hasFDerivAt_fderiv_vecPot hK hμK hj hjb hx).differentiableAt.hasFDerivAt

/-- `∇ div A = 0` off the carrier, since `div A` vanishes on the open set `Kᶜ`. -/
theorem D2_grad_div (hdiv : DivFreeCurrent μ j) {x : Space} (hx : x ∈ Kᶜ) (w : Space) :
    divergence (fderiv ℝ (fderiv ℝ (vecPot μ j)) x w) = 0 := by
  have hU : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have h1 : HasFDerivAt (fun z => divergenceCLM (fderiv ℝ (vecPot μ j) z))
      (divergenceCLM.comp (fderiv ℝ (fderiv ℝ (vecPot μ j)) x)) x :=
    divergenceCLM.hasFDerivAt.comp x (hasFDerivAt_fderiv_vecPot' hK hμK hj hjb hx)
  have h0 : HasFDerivAt (fun z => divergenceCLM (fderiv ℝ (vecPot μ j) z)) (0 : Space →L[ℝ] ℝ)
      x := by
    refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with z hz
    exact divergence_fderiv_vecPot hK hμK hj hjb hdiv hz
  have := congrArg (fun L : Space →L[ℝ] ℝ => L w) (h1.unique h0)
  simp only [coe_comp, Function.comp_apply, zero_apply] at this
  exact this

theorem hasFDerivAt_curl_vecPot {x : Space} (hx : x ∈ Kᶜ) :
    HasFDerivAt (Vacuum.fieldCurl (vecPot μ j))
      (curlCLM.comp (fderiv ℝ (fderiv ℝ (vecPot μ j)) x)) x := by
  rw [fieldCurl_eq_curlCLM]
  exact curlCLM.hasFDerivAt.comp x (hasFDerivAt_fderiv_vecPot' hK hμK hj hjb hx)

/-- **`div B = 0`** off the carrier, `B = curl A` being a curl (symmetry of `D²A`). -/
theorem fieldDiv_curl_vecPot {x : Space} (hx : x ∈ Kᶜ) :
    Vacuum.fieldDiv (Vacuum.fieldCurl (vecPot μ j)) x = 0 := by
  rw [Vacuum.fieldDiv, (hasFDerivAt_curl_vecPot hK hμK hj hjb hx).fderiv,
    Forms.divOp_eq_divergence, divergence_apply]
  set D := fderiv ℝ (fderiv ℝ (vecPot μ j)) x
  have s := fun a b c => congrArg (fun v : Space => v c) (D2_symm hK hμK hj hjb hx (basis a)
    (basis b))
  simp only at s
  simp only [coe_comp, Function.comp_apply]
  change curl (D (basis 0)) 0 + curl (D (basis 1)) 1 + curl (D (basis 2)) 2 = 0
  rw [(curl_coords _).1, (curl_coords _).2.1, (curl_coords _).2.2]
  linarith [s 0 1 2, s 0 2 1, s 1 2 0]

/-- **Ampère's law in vacuum, the paper's route**: `curl B = ∇ div A - ΔA = 0` off the
carrier. -/
theorem fieldCurl_curl_vecPot (hdiv : DivFreeCurrent μ j) {x : Space} (hx : x ∈ Kᶜ) :
    Vacuum.fieldCurl (Vacuum.fieldCurl (vecPot μ j)) x = 0 := by
  rw [Vacuum.fieldCurl, (hasFDerivAt_curl_vecPot hK hμK hj hjb hx).fderiv,
    Forms.curlOp_eq_curl]
  have s := fun a b c => congrArg (fun v : Space => v c) (D2_symm hK hμK hj hjb hx (basis a)
    (basis b))
  have l := fun c => congrArg (fun v : Space => v c) (D2_laplacian hK hμK hj hjb hx)
  have g := fun a => D2_grad_div hK hμK hj hjb hdiv hx (basis a)
  simp only [PiLp.add_apply, PiLp.zero_apply] at s l
  simp only [divergence_apply] at g
  refine space_ext ?_ ?_ ?_ <;>
    simp only [(curl_coords _).1, (curl_coords _).2.1, (curl_coords _).2.2, coe_comp,
      Function.comp_apply, PiLp.zero_apply, curlCLM_eq_curl]
  · linarith [s 1 0 1, s 2 0 2, l 0, g 0]
  · linarith [s 2 1 2, s 0 1 0, l 1, g 1]
  · linarith [s 0 2 0, s 1 2 1, l 2, g 2]

/-- `B = curl A` is `C²` (indeed smooth) off the carrier. -/
theorem contDiffOn_curl_vecPot : ContDiffOn ℝ 2 (Vacuum.fieldCurl (vecPot μ j)) Kᶜ := by
  have hU : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have h := (contDiffOn_vecPot hK hμK hj hjb 3).fderiv_of_isOpen hU (m := 2) (by norm_num)
  rw [fieldCurl_eq_curlCLM]
  exact curlCLM.contDiff.comp_contDiffOn h

/-- **Proposition [currents], first part, by the paper's route**: `B = curl A` is a vacuum
field off the carrier. -/
theorem vacuumField_curl_vecPot (hdiv : DivFreeCurrent μ j) :
    Vacuum.VacuumField Kᶜ (Vacuum.fieldCurl (vecPot μ j)) where
  isOpen := hK.isClosed.isOpen_compl
  contDiffOn := contDiffOn_curl_vecPot hK hμK hj hjb
  div_eq_zero _ hx := fieldDiv_curl_vecPot hK hμK hj hjb hx
  curl_eq_zero _ hx := fieldCurl_curl_vecPot hK hμK hj hjb hdiv hx

/-- **`curl A` is the Biot–Savart field** off the carrier. -/
theorem curl_vecPot_eq_biotSavart {x : Space} (hx : x ∈ Kᶜ) :
    Vacuum.fieldCurl (vecPot μ j) x = biotSavartMeasure μ j x := by
  rw [fieldCurl_eq_curlCLM]
  beta_reduce
  rw [(hasFDerivAt_vecPot hK hμK hj hjb hx).fderiv, map_smul,
    ← curlCLM.integral_comp_comm (integrable_S1 hK hμK hj hjb hx), biotSavartMeasure, neg_smul,
    ← smul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_of_measure_compl hμK] with y _
  rw [curlCLM_eq_curl, curl_of_inner_smul _ (inverseCube (x - y)) (j y) fun v => rfl,
    cross_anticomm'', neg_neg]

/-! ## Step 3: `A(x) = -(4π)⁻¹ ∫ ⟪(x - y)/|x - y|³, j(y)⟫ y dμ` (second integration by parts) -/

omit hK hj hjb in
theorem integrable_of_carrier {E : Type*} [NormedAddCommGroup E] {f : Space → E}
    (hm : AEStronglyMeasurable f μ) {C : ℝ} (hb : ∀ y ∈ K, ‖f y‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hm C
    (by filter_upwards [ae_mem_of_measure_compl hμK] with y hy using hb y hy)

omit [IsFiniteMeasure μ] hK hμK hj hjb in
theorem continuousOn_inverseCube_sub {x : Space} (hx : x ∈ Kᶜ) :
    ContinuousOn (fun y : Space => inverseCube (x - y)) K :=
  inverseCube_contDiffOn.continuousOn.comp (continuousOn_const.sub continuousOn_id)
    fun _ hy => sub_ne_zero_of_notMem hx hy

/-- **Step 3** (paper: "multiply the same identity by `y_i` and integrate by parts"). -/
theorem vecPot_eq_moment (hdiv : DivFreeCurrent μ j) {x : Space} (hx : x ∈ Kᶜ) :
    vecPot μ j x = -(4 * Real.pi)⁻¹ • ∫ y, S2 (j y) y (inverseCube (x - y)) ∂μ := by
  obtain ⟨ρ, hρ⟩ := hK.isBounded.exists_norm_le
  have hG : ContinuousOn (fun y : Space => G0 (x - y)) K :=
    contDiffOn_G0.continuousOn.comp (continuousOn_const.sub continuousOn_id)
      fun y hy => sub_ne_zero_of_notMem hx hy
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hG
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (continuousOn_inverseCube_sub hx)
  have hI1 : Integrable (fun y => G0 (x - y) • j y) μ := by
    refine integrable_of_carrier hμK
      ((aestronglyMeasurable_of_continuousOn_carrier hK hμK hG).smul hj) (C := M0 * Mj)
      fun y hy => ?_
    rw [norm_smul]
    exact mul_le_mul (hM0 y hy) (hjb y) (norm_nonneg _) ((norm_nonneg _).trans (hM0 y hy))
  have hI2 : Integrable (fun y => S2 (j y) y (inverseCube (x - y))) μ := by
    refine integrable_of_carrier hμK
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((continuous_S2.comp_aestronglyMeasurable (hj.prodMk aestronglyMeasurable_id)).prodMk
          (aestronglyMeasurable_of_continuousOn_carrier hK hμK
            (continuousOn_inverseCube_sub hx)))) (C := Mj * ρ * M1)
      fun y hy => ?_
    refine (le_opNorm _ _).trans (mul_le_mul ((norm_S2_le _ _).trans ?_) (hM1 y hy)
      (norm_nonneg _) (by have := (norm_nonneg _).trans (hjb y)
                          have := (norm_nonneg _).trans (hρ y hy); positivity))
    exact mul_le_mul (hjb y) (hρ y hy) (norm_nonneg _) ((norm_nonneg _).trans (hjb y))
  refine ext_inner_left ℝ fun w => ?_
  -- the integration by parts against `f(y) = ⟪w, y⟫ |x - y|⁻¹`
  have hU : IsOpen ({x}ᶜ : Set Space) := isOpen_compl_singleton
  have hKU : K ⊆ {x}ᶜ := fun y hy e => hx (e ▸ hy)
  have hf : ContDiffOn ℝ ∞ (fun y => ⟪w, y⟫ * G0 (x - y)) {x}ᶜ :=
    ((innerSL ℝ w).contDiff.contDiffOn).mul (contDiffOn_G0.comp
      (contDiffOn_const.sub contDiffOn_id) fun y hy => sub_ne_zero.mpr fun e => hy e.symm)
  have h0 := integral_fderiv_current_eq_zero hdiv hK hμK hU hKU hf
  have e : ∫ y, fderiv ℝ (fun y => ⟪w, y⟫ * G0 (x - y)) y (j y) ∂μ =
      ∫ y, (innerSL ℝ w (S2 (j y) y (inverseCube (x - y))) +
        innerSL ℝ w (G0 (x - y) • j y)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_of_measure_compl hμK] with y hy
    have hd := ((innerSL ℝ w).hasFDerivAt (x := y)).mul
      (hasFDerivAt_G0_sub (sub_ne_zero_of_notMem hx hy))
    rw [show (fun y => ⟪w, y⟫ * G0 (x - y)) = ⇑((innerSL ℝ) w) * fun y => G0 (x - y) from rfl,
      hd.fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, S2_apply,
      inner_smul_right]
    rw [real_inner_comm (j y)]
    ring
  rw [e, integral_add ((innerSL ℝ w).integrable_comp hI2) ((innerSL ℝ w).integrable_comp hI1),
    (innerSL ℝ w).integral_comp_comm hI2, (innerSL ℝ w).integral_comp_comm hI1] at h0
  simp only [innerSL_apply_apply] at h0
  rw [vecPot, inner_smul_right, inner_smul_right]
  change (4 * Real.pi)⁻¹ * ⟪w, ∫ y, G0 (x - y) • j y ∂μ⟫ = _
  linear_combination (4 * Real.pi)⁻¹ * h0

/-! ## Step 4: the `D²G` bound and `B = O(|x|⁻³)` -/

/-- **Step 4.** If the carrier lies in the ball of radius `ρ` and `|x| > 2ρ`, then
`|DA(x)| ≤ (4π)⁻¹ · 32 |x|⁻³ ∫ |y| |j(y)| dμ`. -/
theorem norm_fderiv_vecPot_le (hdiv : DivFreeCurrent μ j) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ y ∈ K, ‖y‖ ≤ ρ)
    {x : Space} (hx : 2 * ρ < ‖x‖) :
    ‖fderiv ℝ (vecPot μ j) x‖ ≤
      (4 * Real.pi)⁻¹ * (32 / ‖x‖ ^ 3) * ∫ y, ‖y‖ * ‖j y‖ ∂μ := by
  have hxK : x ∈ Kᶜ := fun h => by
    have := hρ x h
    linarith
  have hxpos : 0 < ‖x‖ := by linarith
  have hU : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  set A2 : Space → Space →L[ℝ] Space := K.indicator fun y => S2 (j y) y with hA2
  have hA2m : AEStronglyMeasurable A2 μ :=
    (continuous_S2.comp_aestronglyMeasurable (hj.prodMk aestronglyMeasurable_id)).indicator
      hK.isClosed.measurableSet
  set ρ' := max ρ 0
  have hA2b : ∀ y, ‖A2 y‖ ≤ max Mj 0 * ρ' := fun y => by
    by_cases hy : y ∈ K
    · rw [hA2, indicator_of_mem hy]
      exact (norm_S2_le _ _).trans (mul_le_mul ((hjb y).trans (le_max_left _ _))
        ((hρ y hy).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
    · rw [hA2, indicator_of_notMem hy, norm_zero]; positivity
  have hD := hasFDerivAt_integral_comp_sub_measure inverseCube isOpen_ne
    (inverseCube_contDiffOn.of_le (by simp)) hK hμK hA2m hA2b
    (fun y hy => sub_ne_zero_of_notMem hxK hy)
  have hev : vecPot μ j =ᶠ[𝓝 x]
      fun z => -(4 * Real.pi)⁻¹ • ∫ y, A2 y (inverseCube (z - y)) ∂μ := by
    filter_upwards [hU.mem_nhds hxK] with z hz
    rw [vecPot_eq_moment hK hμK hj hjb hdiv hz]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_of_measure_compl hμK] with y hy
    rw [hA2, indicator_of_mem hy]
  rw [((hD.const_smul (-(4 * Real.pi)⁻¹)).congr_of_eventuallyEq hev).fderiv, norm_smul,
    norm_neg, norm_inv, Real.norm_of_nonneg (by positivity), mul_assoc]
  gcongr
  have hmom : Integrable (fun y => ‖y‖ * ‖j y‖ * (32 / ‖x‖ ^ 3)) μ :=
    integrable_of_carrier hμK
      (((continuous_norm.comp_aestronglyMeasurable aestronglyMeasurable_id).mul
        hj.norm).mul_const _) (C := ρ' * max Mj 0 * (32 / ‖x‖ ^ 3)) fun y hy => by
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      · exact (hρ y hy).trans (le_max_left _ _)
      · exact (hjb y).trans (le_max_left _ _)
  calc ‖∫ y, (A2 y).comp (fderiv ℝ inverseCube (x - y)) ∂μ‖
      ≤ ∫ y, ‖(A2 y).comp (fderiv ℝ inverseCube (x - y))‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖y‖ * ‖j y‖ * (32 / ‖x‖ ^ 3) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hmom ?_
      filter_upwards [ae_mem_of_measure_compl hμK] with y hy
      have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y
        linarith [hρ y hy]
      have hxy0 : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hxy
      have hM := inverseCube_derivative_bound (sub_ne_zero_of_notMem hxK hy)
      have h3 : 4 / ‖x - y‖ ^ 3 ≤ 32 / ‖x‖ ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (‖x‖ / 2) ^ 3 ≤ ‖x - y‖ ^ 3 := pow_le_pow_left₀ (by positivity) hxy 3
        nlinarith
      rw [hA2, indicator_of_mem hy]
      calc ‖(S2 (j y) y).comp (fderiv ℝ inverseCube (x - y))‖
          ≤ ‖S2 (j y) y‖ * ‖fderiv ℝ inverseCube (x - y)‖ := opNorm_comp_le _ _
        _ ≤ ‖j y‖ * ‖y‖ * (32 / ‖x‖ ^ 3) := by
          gcongr
          · exact norm_S2_le _ _
          · exact hM.trans h3
        _ = ‖y‖ * ‖j y‖ * (32 / ‖x‖ ^ 3) := by ring
    _ = 32 / ‖x‖ ^ 3 * ∫ y, ‖y‖ * ‖j y‖ ∂μ := by rw [integral_mul_const, mul_comm]

/-- **Proposition [currents], second part, by the paper's route**: `B = curl A = O(|x|⁻³)`. -/
theorem curl_vecPot_decay (hdiv : DivFreeCurrent μ j) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ y ∈ K, ‖y‖ ≤ ρ)
    {x : Space} (hx : 2 * ρ < ‖x‖) :
    ‖Vacuum.fieldCurl (vecPot μ j) x‖ ≤
      ‖curlCLM‖ * ((4 * Real.pi)⁻¹ * (32 / ‖x‖ ^ 3) * ∫ y, ‖y‖ * ‖j y‖ ∂μ) := by
  rw [fieldCurl_eq_curlCLM]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
    (norm_fderiv_vecPot_le hK hμK hj hjb hdiv hρ0 hρ hx) (norm_nonneg _))

end Carrier


/-! ## The proposition for a compactly supported `C¹` density -/

section Density

variable {J : Space → Space}

theorem hasFDerivAt_component (hJ : ContDiff ℝ 1 J) (i : Fin 3) (y : Space) :
    HasFDerivAt (fun y => J y i) ((EuclideanSpace.proj i).comp (fderiv ℝ J y)) y := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp y
    ((hJ.differentiable (by norm_num)) y).hasFDerivAt
  exact h

/-- **A pointwise divergence-free `C¹` density is divergence free in the sense of
distributions** (integration by parts against test functions). -/
theorem divFreeCurrent_of_density (hJ : ContDiff ℝ 1 J)
    (hdiv : ∀ y, divergence (fderiv ℝ J y) = 0) :
    DivFreeCurrent (volume.restrict (tsupport J)) J := by
  intro φ hφ hφc
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_right]]
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφd : Differentiable ℝ φ := hφ1.differentiable (by norm_num)
  have hJc : Continuous (fderiv ℝ J) := hJ.continuous_fderiv (by norm_num)
  have hφc' : Continuous (fderiv ℝ φ) := hφ1.continuous_fderiv (by norm_num)
  -- integration by parts in each coordinate direction
  have ibp : ∀ i : Fin 3, ∫ y, J y i * fderiv ℝ φ y (basis i) =
      -∫ y, fderiv ℝ J y (basis i) i * φ y := fun i => by
    have e : ∀ y, fderiv ℝ (fun y => J y i) y (basis i) = fderiv ℝ J y (basis i) i := fun y => by
      rw [(hasFDerivAt_component hJ i y).fderiv]; rfl
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y => J y i) (g := φ) (v := basis i)
      (by
        simp only [e]
        exact ((((EuclideanSpace.proj i).continuous.comp
          (hJc.clm_apply continuous_const)).mul hφ.continuous).integrable_of_hasCompactSupport
          hφc.mul_left))
      ((((EuclideanSpace.proj i).continuous.comp hJ.continuous).mul
        (hφc'.clm_apply continuous_const)).integrable_of_hasCompactSupport
          (hφc.fderiv_apply (𝕜 := ℝ) (basis i)).mul_left)
      ((((EuclideanSpace.proj i).continuous.comp hJ.continuous).mul
        hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun y _ => (hasFDerivAt_component hJ i y).differentiableAt) (fun y _ => hφd y)
    simpa only [e] using this
  have hint : ∀ i : Fin 3, Integrable (fun y => J y i * fderiv ℝ φ y (basis i)) := fun i =>
    (((EuclideanSpace.proj i).continuous.comp hJ.continuous).mul
      (hφc'.clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) (basis i)).mul_left
  have hint' : ∀ i : Fin 3, Integrable (fun y => fderiv ℝ J y (basis i) i * φ y) := fun i =>
    ((((EuclideanSpace.proj i).continuous.comp (hJc.clm_apply continuous_const)).mul
      hφ.continuous)).integrable_of_hasCompactSupport hφc.mul_left
  have fb : ∀ y (i : Fin 3), fderiv ℝ φ y (basis i) = (∇ φ y) i := fun y i => by
    rw [fderiv_apply_eq_inner', basis, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  have e1 : ∀ y, ⟪∇ φ y, J y⟫ = J y 0 * fderiv ℝ φ y (basis 0) +
      J y 1 * fderiv ℝ φ y (basis 1) + J y 2 * fderiv ℝ φ y (basis 2) := fun y => by
    simp only [fb, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  have e2 : ∀ y, fderiv ℝ J y (basis 0) 0 * φ y + fderiv ℝ J y (basis 1) 1 * φ y +
      fderiv ℝ J y (basis 2) 2 * φ y = 0 := fun y => by
    have := hdiv y
    rw [divergence_apply] at this
    rw [← add_mul, ← add_mul, this, zero_mul]
  simp only [e1]
  have h01 : Integrable (fun y => J y 0 * fderiv ℝ φ y (basis 0) +
      J y 1 * fderiv ℝ φ y (basis 1)) := (hint 0).add (hint 1)
  have h01' : Integrable (fun y => fderiv ℝ J y (basis 0) 0 * φ y +
      fderiv ℝ J y (basis 1) 1 * φ y) := (hint' 0).add (hint' 1)
  rw [integral_add h01 (hint 2), integral_add (hint 0) (hint 1), ibp, ibp, ibp]
  have := integral_add h01' (hint' 2)
  rw [integral_add (hint' 0) (hint' 1)] at this
  simp only [e2, integral_zero] at this
  linarith

theorem integral_restrict_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space → Space →L[ℝ] E) :
    ∫ y, F y (J y) ∂(volume.restrict (tsupport J)) = ∫ y, F y (J y) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, map_zero]

/-- **Proposition [currents], by the paper's route.** Let `J` be a compactly supported `C¹`
current density with `div J = 0`, `A(x) = (4π)⁻¹ ∫ J(y)/|x - y| dy` and `B = curl A`. Then `B`
is a vacuum field on the complement of `supp J` (hence on each of its components), it is the
Biot–Savart field of `J` there, and if `supp J` lies in the ball of radius `ρ`, then
`|B(x)| ≤ ‖curl‖ (4π)⁻¹ 32 |x|⁻³ ∫ |y| |J(y)| dy` for `|x| > 2ρ`. -/
theorem currents_density (hJ : ContDiff ℝ 1 J) (hc : HasCompactSupport J)
    (hdiv : ∀ y, divergence (fderiv ℝ J y) = 0) :
    Vacuum.VacuumField (tsupport J)ᶜ (Vacuum.fieldCurl (vecPot volume J)) ∧
      (∀ x ∈ (tsupport J)ᶜ,
        Vacuum.fieldCurl (vecPot volume J) x = biotSavartMeasure volume J x) ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x : Space, 2 * ρ < ‖x‖ →
        ‖Vacuum.fieldCurl (vecPot volume J) x‖ ≤
          ‖curlCLM‖ * ((4 * Real.pi)⁻¹ * (32 / ‖x‖ ^ 3) * ∫ y, ‖y‖ * ‖J y‖) := by
  set K := tsupport J
  have hK : IsCompact K := hc
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hμK : volume.restrict K Kᶜ = 0 := by
    rw [Measure.restrict_apply hK.isClosed.measurableSet.compl, compl_inter_self, measure_empty]
  obtain ⟨Mj, hMj⟩ := hJ.continuous.bounded_above_of_compact_support hc
  have hj : AEStronglyMeasurable J (volume.restrict K) := hJ.continuous.aestronglyMeasurable
  have hd := divFreeCurrent_of_density hJ hdiv
  have hA : vecPot volume J = vecPot (volume.restrict K) J := funext fun x => by
    rw [vecPot, vecPot]
    congr 1
    exact (integral_restrict_tsupport (fun y => ‖x - y‖⁻¹ • ContinuousLinearMap.id ℝ Space)).symm
  have hBS : biotSavartMeasure volume J = biotSavartMeasure (volume.restrict K) J :=
    funext fun x => by
      rw [biotSavartMeasure, biotSavartMeasure]
      congr 1
      exact (integral_restrict_tsupport fun y => crossBilinear.flip (inverseCube (x - y))).symm
  have hmom : ∫ y, ‖y‖ * ‖J y‖ ∂(volume.restrict K) = ∫ y, ‖y‖ * ‖J y‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, mul_zero]
  obtain ⟨ρ, hρ⟩ := hK.isBounded.exists_norm_le
  rw [hA, hBS]
  refine ⟨vacuumField_curl_vecPot hK hμK hj hMj hd,
    fun x hx => curl_vecPot_eq_biotSavart hK hμK hj hMj hx,
    max ρ 0, le_max_right _ _, fun x hx => ?_⟩
  rw [← hmom]
  exact curl_vecPot_decay hK hμK hj hMj hd (le_max_right _ _)
    (fun y hy => (hρ y hy).trans (le_max_left _ _)) hx

end Density

end PlasmaLean.Fields.Potential
