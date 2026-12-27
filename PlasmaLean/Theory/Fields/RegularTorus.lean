/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.FormFluxSurfacePeriods
public import PlasmaLean.Theory.Fields.QSParallel
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Regular level tori are field tori (paper, Proposition [regular])

Let `K (u, φ) = cylPoint (R u φ) φ (Z u φ)` be a `C²` doubly `2π`-periodic immersed torus in
`{R > 0}`, contained in an open set `U` on which `B` is `C¹` and divergence-free and `s` is a
`C²` first integral (`B · ∇s = 0`) with `s ∘ K` constant and `∇s ≠ 0` on the torus. If
`B(φ) ≠ 0` on the torus and each section `u ↦ (R, Z)(u, φ)` winds once (or minus once) about a
continuous periodic reference point, then after reparametrising `u` the torus is a field torus
in the sense of `Contract.IotaOnTorus`.

The proof follows the paper. With `Y = ∇s / |∇s|²` the 1-form `λ = ⟪Y × B, ·⟫` restricts to a
closed form on the torus that annihilates `B` (`regular_torusForm_symm`, from `div B = 0`,
`B s = 0`, `Y s = 1`); its potential `χ` on the parameter plane gives the angle
`θ = (2π / P) χ + ι φ` with `ι = −Q / P` (`P`, `Q` the periods of `λ`), which increases with `u`
and is constant along `B` up to `ι φ`. Inverting `(u, φ) ↦ (θ, φ)` gives the new
parametrisation.

Main results: `fieldTorus_of_regular_level` (windings `(1, 0)`, with the period formula for `ι`)
and `fieldTorus_of_regular_level_winding` (each section winds `±1`, any winding in `φ`).
-/

open Set Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace Gradient

@[expose] public section
noncomputable section

namespace PlasmaLean.Forms

open PlasmaLean.Vacuum PlasmaLean.Fields PlasmaLean.Contract PlasmaLean.Fields.PoleJet

/-! ## Linear algebra -/

theorem clm_eq_sum (L : Space →L[ℝ] Space) (w : Space) :
    L w = w 0 • L (coordVec 0) + w 1 • L (coordVec 1) + w 2 • L (coordVec 2) := by
  have hw : w = w 0 • coordVec 0 + w 1 • coordVec 1 + w 2 • coordVec 2 := by
    ext i
    fin_cases i <;> simp [coordVec]
  conv_lhs => rw [hw]
  simp only [map_add, map_smul]

/-- The antisymmetric part of a linear map is its curl: `⟪L u, v⟫ − ⟪L v, u⟫ = ⟪curl L, u × v⟫`.
-/
theorem inner_sub_inner_eq_curlOp (L : Space →L[ℝ] Space) (u v : Space) :
    ⟪L u, v⟫ - ⟪L v, u⟫ = ⟪curlOp L, cross u v⟫ := by
  rw [clm_eq_sum L u, clm_eq_sum L v]
  simp only [curlOp, cross, PiLp.inner_apply, Fin.sum_univ_three, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, cross_apply,
    Matrix.cons_val]
  ring

/-- The derivative of `x ↦ Y x × B x`, as a linear map. -/
def crossDeriv (Y B : Space) (L₁ L₂ : Space →L[ℝ] Space) : Space →L[ℝ] Space :=
  (crossBilinear.flip B).comp L₁ + (crossBilinear Y).comp L₂

theorem crossDeriv_apply (Y B : Space) (L₁ L₂ : Space →L[ℝ] Space) (w : Space) :
    crossDeriv Y B L₁ L₂ w = cross (L₁ w) B + cross Y (L₂ w) := rfl

/-- `curl (Y × B) = Y div B − B div Y + (B · ∇) Y − (Y · ∇) B`, paired with `n`. -/
theorem inner_curlOp_crossDeriv (Y B n : Space) (L₁ L₂ : Space →L[ℝ] Space) :
    ⟪curlOp (crossDeriv Y B L₁ L₂), n⟫ =
      divOp L₂ * ⟪Y, n⟫ - divOp L₁ * ⟪B, n⟫ + ⟪L₁ B, n⟫ - ⟪L₂ Y, n⟫ := by
  rw [clm_eq_sum L₁ B, clm_eq_sum L₂ Y]
  simp only [curlOp, divOp, crossDeriv_apply, cross, PiLp.inner_apply, Fin.sum_univ_three,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    cross_apply, Matrix.cons_val, map_add]
  ring

/-- **The key identity for closedness.** If `n ⊥ B`, `div L₂ = 0`, and `L₁`, `L₂` are the
derivatives of `Y`, `B` where `⟪Y, n⟫` and `⟪B, n⟫` are constant with `n = ∇s` (Hessian `H`
symmetric), then `curl (Y × B) ⊥ n`. -/
theorem inner_curlOp_crossDeriv_eq_zero {Y B n : Space} {L₁ L₂ H : Space →L[ℝ] Space}
    (hBn : ⟪B, n⟫ = 0) (hdiv : divOp L₂ = 0) (h₁ : ∀ w, ⟪L₁ w, n⟫ + ⟪Y, H w⟫ = 0)
    (h₂ : ∀ w, ⟪L₂ w, n⟫ + ⟪B, H w⟫ = 0) (hH : ∀ a b, ⟪H a, b⟫ = ⟪H b, a⟫) :
    ⟪curlOp (crossDeriv Y B L₁ L₂), n⟫ = 0 := by
  rw [inner_curlOp_crossDeriv, hdiv, hBn]
  have e1 := h₁ B
  have e2 := h₂ Y
  have e3 := hH B Y
  rw [real_inner_comm Y (H B), real_inner_comm B (H Y)] at *
  linear_combination e1 - e2 - e3

/-- If `u, v ⊥ n`, `n ≠ 0` and `curl L ⊥ n`, then `⟪L u, v⟫ = ⟪L v, u⟫`. -/
theorem inner_symm_of_curlOp_orth {L : Space →L[ℝ] Space} {u v n : Space} (hn : n ≠ 0)
    (hu : ⟪u, n⟫ = 0) (hv : ⟪v, n⟫ = 0) (hc : ⟪curlOp L, n⟫ = 0) : ⟪L u, v⟫ = ⟪L v, u⟫ := by
  have h := inner_sub_inner_eq_curlOp L u v
  have hp : cross n (cross u v) = 0 := by
    rw [real_inner_comm] at hu hv
    exact cross_cross_eq_zero hu hv
  have hp' : cross (cross u v) n = 0 := by
    rw [PlasmaLean.Fields.QSRank.cross_anticomm', hp, neg_zero]
  rw [eq_smul_of_cross_eq_zero hp' hn, inner_smul_right, hc, mul_zero] at h
  linarith

/-! ## The 1-form `λ = ⟪Y × B, ·⟫`, `Y = ∇s / |∇s|²` -/

section Analytic

variable {s : Space → ℝ} {B : Space → Space} {U : Set Space}

/-- `Y = ∇s / |∇s|²`, so that `Y s = 1` where `∇s ≠ 0`. -/
def Yfield (s : Space → ℝ) (x : Space) : Space := (‖∇ s x‖ ^ 2)⁻¹ • ∇ s x

/-- `W = Y × B`; the 1-form `λ = ι_B ι_Y vol` is `⟪W, ·⟫`. -/
def Wfield (s : Space → ℝ) (B : Space → Space) (x : Space) : Space :=
  cross (Yfield s x) (B x)

/-- The regular part `{x ∈ U | ∇s x ≠ 0}`. -/
def regSet (s : Space → ℝ) (U : Set Space) : Set Space := {x | x ∈ U ∧ ∇ s x ≠ 0}

theorem contDiffOn_gradient (hs : ContDiffOn ℝ 2 s U) (hU : IsOpen U) :
    ContDiffOn ℝ 1 (∇ s) U := by
  have h := hs.fderiv_of_isOpen hU (m := 1) (by norm_num)
  have e : ∇ s = fun x =>
      (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap (fderiv ℝ s x) := rfl
  rw [e]
  exact (ContinuousLinearMap.contDiff _).comp_contDiffOn h

theorem isOpen_regSet (hs : ContDiffOn ℝ 2 s U) (hU : IsOpen U) : IsOpen (regSet s U) :=
  (contDiffOn_gradient hs hU).continuousOn.isOpen_inter_preimage hU isOpen_ne

theorem regSet_subset : regSet s U ⊆ U := fun _ hx => hx.1

theorem contDiffOn_Yfield (hs : ContDiffOn ℝ 2 s U) (hU : IsOpen U) :
    ContDiffOn ℝ 1 (Yfield s) (regSet s U) := by
  have hg := (contDiffOn_gradient hs hU).mono (t := regSet s U) fun _ hx => hx.1
  have hn : ContDiffOn ℝ 1 (fun x => ‖∇ s x‖ ^ 2) (regSet s U) := by
    have : (fun x => ‖∇ s x‖ ^ 2) = fun x => ⟪∇ s x, ∇ s x⟫ := by
      funext x; rw [real_inner_self_eq_norm_sq]
    rw [this]
    exact hg.inner ℝ hg
  exact (hn.inv fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr hx.2)).smul hg

theorem contDiffOn_Wfield (hs : ContDiffOn ℝ 2 s U) (hU : IsOpen U) (hB : ContDiffOn ℝ 1 B U) :
    ContDiffOn ℝ 1 (Wfield s B) (regSet s U) := by
  have e : Wfield s B = fun x => crossBilinear (Yfield s x) (B x) := rfl
  rw [e]
  exact crossBilinear.isBoundedBilinearMap.contDiff.comp_contDiffOn
    ((contDiffOn_Yfield hs hU).prodMk (hB.mono (t := regSet s U) fun _ hx => hx.1))

theorem inner_Yfield_gradient {x : Space} (hx : ∇ s x ≠ 0) : ⟪Yfield s x, ∇ s x⟫ = 1 := by
  rw [Yfield, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

/-- If `⟪f, g⟫` is locally constant at `q`, its derivative vanishes. -/
theorem inner_fderiv_add_eq_zero {f g : Space → Space} {q : Space} {c : ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q)
    (hc : ∀ᶠ x in 𝓝 q, ⟪f x, g x⟫ = c) (w : Space) :
    ⟪fderiv ℝ f q w, g q⟫ + ⟪f q, fderiv ℝ g q w⟫ = 0 := by
  have h := hf.hasFDerivAt.inner ℝ hg.hasFDerivAt
  have h0 : HasFDerivAt (fun x => ⟪f x, g x⟫) (0 : Space →L[ℝ] ℝ) q :=
    (hasFDerivAt_const c q).congr_of_eventuallyEq hc
  have := congrArg (fun L : Space →L[ℝ] ℝ => L w) (h.unique h0)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, zero_apply] at this
  linarith

/-- The Hessian is symmetric. -/
theorem inner_fderiv_gradient_symm {q : Space} (hs : ContDiffAt ℝ 2 s q) (a b : Space) :
    ⟪fderiv ℝ (∇ s) q a, b⟫ = ⟪fderiv ℝ (∇ s) q b, a⟫ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ s) q :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc : HasFDerivAt (∇ s)
      ((toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ s) q)) q :=
    (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
      q hd.hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ s q :=
    hs.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    toDual_symm_apply]
  exact hsymm a b

theorem fderiv_Wfield {q : Space} (hY : DifferentiableAt ℝ (Yfield s) q)
    (hB : DifferentiableAt ℝ B q) :
    fderiv ℝ (Wfield s B) q =
      crossDeriv (Yfield s q) (B q) (fderiv ℝ (Yfield s) q) (fderiv ℝ B q) := by
  have h := crossBilinear.hasFDerivAt_of_bilinear hY.hasFDerivAt hB.hasFDerivAt
  have e : Wfield s B = fun x => crossBilinear (Yfield s x) (B x) := rfl
  rw [e, h.fderiv]
  ext1 w
  rw [crossDeriv_apply, add_comm]
  rfl

end Analytic

/-! ## Closedness of `λ` on the torus -/

section Closed

variable {R Z : ℝ → ℝ → ℝ} {s : Space → ℝ} {B : Space → Space} {U : Set Space} {c : ℝ}

/-- The torus is tangent to the level sets of `s`. -/
theorem inner_fderiv_torusMap_gradient (hT : PeriodicC2Torus R Z) (hUo : IsOpen U)
    (hs : ContDiffOn ℝ 2 s U) (hKU : ∀ p, torusMap R Z p ∈ U)
    (hsK : ∀ p, s (torusMap R Z p) = c) (p v : ℝ × ℝ) :
    ⟪fderiv ℝ (torusMap R Z) p v, ∇ s (torusMap R Z p)⟫ = 0 := by
  have hK : HasFDerivAt (torusMap R Z) (fderiv ℝ (torusMap R Z) p) p :=
    (hT.contDiff_torusMap.differentiable (by norm_num) p).hasFDerivAt
  have hsd : DifferentiableAt ℝ s (torusMap R Z p) :=
    (hs.contDiffAt (hUo.mem_nhds (hKU p))).differentiableAt (by norm_num)
  have h1 := hsd.hasFDerivAt.comp p hK
  have h0 : HasFDerivAt (s ∘ torusMap R Z) (0 : ℝ × ℝ →L[ℝ] ℝ) p := by
    have : s ∘ torusMap R Z = fun _ => c := funext hsK
    rw [this]; exact hasFDerivAt_const c p
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (h1.unique h0)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply] at this
  rw [real_inner_comm, ← fderiv_apply_eq_inner]
  exact this

/-- **The 1-form `λ` is closed on the torus** (paper, `ds ∧ dλ = 0`): its pull-back to the
parameter plane has symmetric derivative. -/
theorem regular_torusForm_symm (hT : PeriodicC2Torus R Z) (hUo : IsOpen U)
    (hB : ContDiffOn ℝ 1 B U) (hdiv : ∀ x ∈ U, fieldDiv B x = 0) (hs : ContDiffOn ℝ 2 s U)
    (hBs : ∀ x ∈ U, ⟪B x, ∇ s x⟫ = 0) (hKU : ∀ p, torusMap R Z p ∈ U)
    (hsK : ∀ p, s (torusMap R Z p) = c) (hds : ∀ p, ∇ s (torusMap R Z p) ≠ 0)
    (p x y : ℝ × ℝ) :
    fderiv ℝ (torusForm (Wfield s B) R Z) p x y = fderiv ℝ (torusForm (Wfield s B) R Z) p y x := by
  have hUo' := isOpen_regSet hs hUo
  have hKU' : ∀ p, torusMap R Z p ∈ regSet s U := fun p => ⟨hKU p, hds p⟩
  have hW := contDiffOn_Wfield hs hUo hB
  have hsymm : IsSymmSndFDerivAt ℝ (torusMap R Z) p :=
    hT.contDiff_torusMap.contDiffAt.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [hT.fderiv_torusForm_apply hUo' hW hKU', hT.fderiv_torusForm_apply hUo' hW hKU',
    hsymm.eq x y]
  congr 1
  set q := torusMap R Z p with hq
  have hqU : q ∈ U := hKU p
  have hqU' : q ∈ regSet s U := hKU' p
  have hYd : DifferentiableAt ℝ (Yfield s) q :=
    ((contDiffOn_Yfield hs hUo).contDiffAt (hUo'.mem_nhds hqU')).differentiableAt one_ne_zero
  have hBd : DifferentiableAt ℝ B q :=
    (hB.contDiffAt (hUo.mem_nhds hqU)).differentiableAt one_ne_zero
  have hgd : DifferentiableAt ℝ (∇ s) q :=
    ((contDiffOn_gradient hs hUo).contDiffAt (hUo.mem_nhds hqU)).differentiableAt one_ne_zero
  rw [fderiv_Wfield hYd hBd]
  refine inner_symm_of_curlOp_orth (hds p)
    (inner_fderiv_torusMap_gradient hT hUo hs hKU hsK p x)
    (inner_fderiv_torusMap_gradient hT hUo hs hKU hsK p y) ?_
  refine inner_curlOp_crossDeriv_eq_zero (H := fderiv ℝ (∇ s) q) (hBs q hqU) (hdiv q hqU)
    (fun w => ?_) (fun w => ?_) (inner_fderiv_gradient_symm (hs.contDiffAt (hUo.mem_nhds hqU)))
  · exact inner_fderiv_add_eq_zero hYd hgd (c := 1) (Filter.eventually_of_mem
      (hUo'.mem_nhds hqU') fun x hx => inner_Yfield_gradient hx.2) w
  · exact inner_fderiv_add_eq_zero hBd hgd (c := 0) (Filter.eventually_of_mem
      (hUo.mem_nhds hqU) fun x hx => hBs x hx) w

/-- **A potential for `λ` on the parameter plane.** -/
theorem exists_regular_potential (hT : PeriodicC2Torus R Z) (hUo : IsOpen U)
    (hB : ContDiffOn ℝ 1 B U) (hdiv : ∀ x ∈ U, fieldDiv B x = 0) (hs : ContDiffOn ℝ 2 s U)
    (hBs : ∀ x ∈ U, ⟪B x, ∇ s x⟫ = 0) (hKU : ∀ p, torusMap R Z p ∈ U)
    (hsK : ∀ p, s (torusMap R Z p) = c) (hds : ∀ p, ∇ s (torusMap R Z p) ≠ 0) :
    ∃ χ : ℝ × ℝ → ℝ, ∀ p, HasFDerivAt χ (torusForm (Wfield s B) R Z p) p := by
  have hKU' : ∀ p, torusMap R Z p ∈ regSet s U := fun p => ⟨hKU p, hds p⟩
  obtain ⟨χ, hχ⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (hT.differentiable_torusForm (isOpen_regSet hs hUo) (contDiffOn_Wfield hs hUo hB)
      hKU').differentiableOn
    (fun p _ x y => regular_torusForm_symm hT hUo hB hdiv hs hBs hKU hsK hds p x y)
  exact ⟨χ, fun p => hχ p (Set.mem_univ p)⟩

end Closed


/-! ## Pointwise linear algebra on the torus -/

section Pointwise

theorem clm_pair_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (L : ℝ × ℝ →L[ℝ] E) (a b : ℝ) : L (a, b) = a • L (1, 0) + b • L (0, 1) := by
  have hv : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul]

theorem norm_sq_eq_sum (x : Space) : ‖x‖ ^ 2 = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]

/-- Coordinates in the frame `T₁, T₂, N = T₁ × T₂`. -/
theorem normal_decomp (T1 T2 v : Space) :
    ‖cross T1 T2‖ ^ 2 • v = ⟪v, cross T2 (cross T1 T2)⟫ • T1 + ⟪v, cross (cross T1 T2) T1⟫ • T2
      + ⟪v, cross T1 T2⟫ • cross T1 T2 := by
  rw [norm_sq_eq_sum]
  ext i
  fin_cases i <;>
  simp [cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

theorem inner_cross_smul_add (N T1 T2 : Space) (μ a b : ℝ) :
    ⟪cross (μ • N) (a • T1 + b • T2), T1⟫ = μ * b * ⟪cross N T2, T1⟫ := by
  simp [cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem inner_cross_cross_eq (T1 T2 : Space) :
    ⟪cross (cross T1 T2) T2, T1⟫ = -‖cross T1 T2‖ ^ 2 := by
  rw [norm_sq_eq_sum]
  simp [cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- A tangent vector with a nonzero `E`-component, where `E ⊥ T₁`, has a nonzero
`T₂`-coefficient, and `⟪Y × B, T₁⟫ ≠ 0` for `Y` normal. -/
theorem tangent_coeffs {T1 T2 Y B E : Space} (hN : cross T1 T2 ≠ 0) {μ : ℝ} (hμ : μ ≠ 0)
    (hY : Y = μ • cross T1 T2) (hBN : ⟪B, cross T1 T2⟫ = 0) (hE1 : ⟪E, T1⟫ = 0)
    (hEB : ⟪B, E⟫ ≠ 0) : ∃ a b : ℝ, B = a • T1 + b • T2 ∧ b ≠ 0 ∧ ⟪cross Y B, T1⟫ ≠ 0 := by
  have hn2 : ‖cross T1 T2‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hN)
  have hdec := normal_decomp T1 T2 B
  rw [hBN, zero_smul, add_zero] at hdec
  obtain ⟨a, b, hB⟩ : ∃ a b : ℝ, B = a • T1 + b • T2 := by
    refine ⟨(‖cross T1 T2‖ ^ 2)⁻¹ * ⟪B, cross T2 (cross T1 T2)⟫,
      (‖cross T1 T2‖ ^ 2)⁻¹ * ⟪B, cross (cross T1 T2) T1⟫, ?_⟩
    rw [mul_smul, mul_smul, ← smul_add, ← hdec, smul_smul, inv_mul_cancel₀ hn2, one_smul]
  have hb : b ≠ 0 := by
    rintro rfl
    apply hEB
    rw [hB, zero_smul, add_zero, real_inner_smul_left, real_inner_comm, hE1, mul_zero]
  refine ⟨a, b, hB, hb, ?_⟩
  rw [hY, hB, inner_cross_smul_add, inner_cross_cross_eq]
  exact mul_ne_zero (mul_ne_zero hμ hb) (neg_ne_zero.mpr hn2)

/-- The unit azimuthal vector `e_φ`. -/
def ePhi (φ : ℝ) : Space := WithLp.toLp 2 ![-sin φ, cos φ, 0]

theorem inner_ePhi_cylPoint (r φ z : ℝ) : ⟪ePhi φ, cylPoint r φ z⟫ = 0 := by
  simp [ePhi, cylPoint, PiLp.inner_apply, Fin.sum_univ_three]
  ring

variable {R Z : ℝ → ℝ → ℝ}

/-- The sections `φ = const` lie in meridian half-planes, so `∂_u K ⊥ e_φ`. -/
theorem inner_ePhi_fderiv_torusMap (hT : PeriodicC2Torus R Z) (p : ℝ × ℝ) :
    ⟪ePhi p.2, fderiv ℝ (torusMap R Z) p (1, 0)⟫ = 0 := by
  obtain ⟨u, φ⟩ := p
  have hK : HasFDerivAt (torusMap R Z) (fderiv ℝ (torusMap R Z) (u, φ)) (u, φ) :=
    (hT.contDiff_torusMap.differentiable (by norm_num) (u, φ)).hasFDerivAt
  have h1 : HasDerivAt (fun t => torusMap R Z (t, φ))
      (fderiv ℝ (torusMap R Z) (u, φ) (1, 0)) u :=
    HasFDerivAt.comp_hasDerivAt (l := torusMap R Z) u hK
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u φ))
  have h2 := (innerSL ℝ (ePhi φ)).hasFDerivAt.comp_hasDerivAt u h1
  have h3 : (⇑(innerSL ℝ (ePhi φ)) ∘ fun t => torusMap R Z (t, φ)) = fun _ => (0 : ℝ) := by
    funext t
    simp only [Function.comp_apply, innerSL_apply_apply]
    exact inner_ePhi_cylPoint _ _ _
  rw [h3] at h2
  have := h2.unique (hasDerivAt_const u (0 : ℝ))
  simpa [innerSL_apply_apply] using this

variable {s : Space → ℝ} {B : Space → Space} {U : Set Space} {c : ℝ}

/-- **Pointwise structure on a regular level torus**: `B = a ∂_u K + b ∂_φ K` with `b ≠ 0`,
and `λ(∂_u) ≠ 0`. -/
theorem regular_pointwise (hT : PeriodicC2Torus R Z) (hUo : IsOpen U)
    (hs : ContDiffOn ℝ 2 s U) (hBs : ∀ x ∈ U, ⟪B x, ∇ s x⟫ = 0)
    (hKU : ∀ p, torusMap R Z p ∈ U) (hsK : ∀ p, s (torusMap R Z p) = c)
    (hds : ∀ p, ∇ s (torusMap R Z p) ≠ 0)
    (himm : ∀ p, cross (fderiv ℝ (torusMap R Z) p (1, 0)) (fderiv ℝ (torusMap R Z) p (0, 1)) ≠ 0)
    (hφ : ∀ p, ⟪B (torusMap R Z p), ePhi p.2⟫ ≠ 0) (q : ℝ × ℝ) :
    ∃ a b : ℝ, B (torusMap R Z q) =
        a • fderiv ℝ (torusMap R Z) q (1, 0) + b • fderiv ℝ (torusMap R Z) q (0, 1) ∧
      b ≠ 0 ∧ torusForm (Wfield s B) R Z q (1, 0) ≠ 0 := by
  have h1 : ⟪∇ s (torusMap R Z q), fderiv ℝ (torusMap R Z) q (1, 0)⟫ = 0 := by
    rw [real_inner_comm]; exact inner_fderiv_torusMap_gradient hT hUo hs hKU hsK q _
  have h2 : ⟪∇ s (torusMap R Z q), fderiv ℝ (torusMap R Z) q (0, 1)⟫ = 0 := by
    rw [real_inner_comm]; exact inner_fderiv_torusMap_gradient hT hUo hs hKU hsK q _
  have hc := eq_smul_of_cross_eq_zero (cross_cross_eq_zero h1 h2) (himm q)
  set κ := ⟪∇ s (torusMap R Z q), cross (fderiv ℝ (torusMap R Z) q (1, 0))
    (fderiv ℝ (torusMap R Z) q (0, 1))⟫ / ‖cross (fderiv ℝ (torusMap R Z) q (1, 0))
    (fderiv ℝ (torusMap R Z) q (0, 1))‖ ^ 2 with hκdef
  have hκ : κ ≠ 0 := by
    intro h0
    apply hds q
    rw [hc, h0, zero_smul]
  have hY : Yfield s (torusMap R Z q) = ((‖∇ s (torusMap R Z q)‖ ^ 2)⁻¹ * κ) •
      cross (fderiv ℝ (torusMap R Z) q (1, 0)) (fderiv ℝ (torusMap R Z) q (0, 1)) := by
    rw [Yfield, mul_smul, ← hc]
  have hμ : (‖∇ s (torusMap R Z q)‖ ^ 2)⁻¹ * κ ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hds q)))) hκ
  have hBN : ⟪B (torusMap R Z q), cross (fderiv ℝ (torusMap R Z) q (1, 0))
      (fderiv ℝ (torusMap R Z) q (0, 1))⟫ = 0 := by
    have h := hBs _ (hKU q)
    rw [hc, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hκ
  obtain ⟨a, b, hB, hb, hW⟩ :=
    tangent_coeffs (himm q) hμ hY hBN (inner_ePhi_fderiv_torusMap hT q) (hφ q)
  exact ⟨a, b, hB, hb, hW⟩

end Pointwise

/-! ## Inverting a monotone angle -/

section Inversion

/-- The derivative `v ↦ (L v, v.2)` of `p ↦ (θ p, p.2)`, invertible when `L (1, 0) ≠ 0`. -/
def angleDerivEquiv (L : ℝ × ℝ →L[ℝ] ℝ) (hL : L (1, 0) ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (((L (1, 0))⁻¹ •
      (ContinuousLinearMap.fst ℝ ℝ ℝ - L (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (by
      apply ContinuousLinearMap.ext
      rintro ⟨a, b⟩
      ext
      · simp [clm_pair_apply L _ b]
        field_simp
        ring
      · simp)
    (by
      apply ContinuousLinearMap.ext
      rintro ⟨a, b⟩
      have h := clm_pair_apply L a b
      simp only [smul_eq_mul] at h
      ext
      · simp [h]
        field_simp
        ring
      · simp)

theorem coe_angleDerivEquiv (L : ℝ × ℝ →L[ℝ] ℝ) (hL : L (1, 0) ≠ 0) :
    (angleDerivEquiv L hL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
  rfl

/-- **Inverting a monotone angle.** If `θ` is `C¹` on the plane with `∂_u θ > 0` and
`θ (u + 2π, φ) = θ (u, φ) + 2π`, then `(u, φ) ↦ (θ, φ)` is a homeomorphism of the plane whose
inverse is differentiable, with the derivative along any line computed from `Dθ`. -/
theorem exists_angle_homeomorph {θ : ℝ × ℝ → ℝ} {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hθ : ∀ p, HasFDerivAt θ (D p) p) (hD : Continuous D) (hpos : ∀ p, 0 < D p (1, 0))
    (hper : ∀ u φ, θ (u + 2 * π, φ) = θ (u, φ) + 2 * π) :
    ∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ p, H p = (θ p, p.2)) ∧ (∀ x, (H.symm x).2 = x.2) ∧
      ∀ x v : ℝ × ℝ, ∃ w : ℝ, HasDerivAt (fun t : ℝ => H.symm (x + t • v)) (w, v.2) 0 ∧
        D (H.symm x) (w, v.2) = v.1 := by
  have hline : ∀ u φ, HasDerivAt (fun t => θ (t, φ)) (D (u, φ) (1, 0)) u := fun u φ =>
    (hθ (u, φ)).comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u φ))
  have hmono : ∀ φ, StrictMono fun u => θ (u, φ) := fun φ =>
    strictMono_of_deriv_pos fun u => by rw [(hline u φ).deriv]; exact hpos (u, φ)
  have hcont : Continuous θ := continuous_iff_continuousAt.2 fun p => (hθ p).continuousAt
  have hiter : ∀ (n : ℕ) u φ, θ (u + n * (2 * π), φ) = θ (u, φ) + n * (2 * π) := by
    intro n
    induction n with
    | zero => intro u φ; simp
    | succ n ih =>
      intro u φ
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih]
      ring
  have h2π : 0 < 2 * π := by positivity
  have hsurj : ∀ X φ, ∃ u, θ (u, φ) = X := by
    intro X φ
    have hc : Continuous fun u => θ (u, φ) := hcont.comp (by fun_prop)
    obtain ⟨n, hn⟩ := exists_nat_gt ((X - θ (0, φ)) / (2 * π))
    obtain ⟨m, hm⟩ := exists_nat_gt ((θ (0, φ) - X) / (2 * π))
    rw [div_lt_iff₀ h2π] at hn hm
    refine mem_range_of_exists_le_of_exists_ge hc ⟨-(m * (2 * π)), ?_⟩ ⟨n * (2 * π), ?_⟩
    · have := hiter m (-(m * (2 * π))) φ
      rw [neg_add_cancel] at this
      linarith
    · have := hiter n 0 φ
      rw [zero_add] at this
      linarith
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (θ p, p.2)
  have hinj : Function.Injective Φ := by
    rintro ⟨u, φ⟩ ⟨u', φ'⟩ h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    rw [(hmono φ).injective h1]
  have hsur : Function.Surjective Φ := by
    rintro ⟨X, φ⟩
    obtain ⟨u, hu⟩ := hsurj X φ
    exact ⟨(u, φ), by simp [Φ, hu]⟩
  have hΦc : Continuous Φ := hcont.prodMk continuous_snd
  have hDc : Continuous fun p => (D p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hD.prodMk continuous_const)
  have hstrict : ∀ p, HasStrictFDerivAt Φ
      ((angleDerivEquiv (D p) (hpos p).ne' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) p := fun p =>
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.Eventually.of_forall fun y => (hθ y).prodMk hasFDerivAt_snd) hDc.continuousAt
  have hopen : IsOpenMap Φ := isOpenMap_of_hasStrictFDerivAt_equiv hstrict
  let H := (Equiv.ofBijective Φ ⟨hinj, hsur⟩).toHomeomorphOfContinuousOpen hΦc hopen
  have hH : ∀ p, H p = (θ p, p.2) := fun p => rfl
  have hH2 : ∀ x, (H.symm x).2 = x.2 := fun x => by
    have := H.apply_symm_apply x
    rw [hH] at this
    exact (Prod.ext_iff.mp this).2
  refine ⟨H, hH, hH2, fun x v => ?_⟩
  have hf : HasFDerivAt Φ ((angleDerivEquiv (D (H.symm x)) (hpos _).ne' :
      (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (H.symm x) := (hstrict _).hasFDerivAt
  have hg := HasFDerivAt.of_local_left_inverse H.symm.continuous.continuousAt hf
    (Filter.Eventually.of_forall fun y => H.apply_symm_apply y)
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hc := hg.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hl (by simp)
  set V := (angleDerivEquiv (D (H.symm x)) (hpos _).ne').symm v with hV
  have hAV : angleDerivEquiv (D (H.symm x)) (hpos _).ne' V = v := by
    rw [hV]; exact ContinuousLinearEquiv.apply_symm_apply _ v
  have h1 : D (H.symm x) V = v.1 := (Prod.ext_iff.mp hAV).1
  have h2 : V.2 = v.2 := (Prod.ext_iff.mp hAV).2
  refine ⟨V.1, ?_, ?_⟩
  · rw [← h2]
    exact hc
  · rw [← h2]
    exact h1

/-- A continuous nowhere-zero function on the plane has constant sign. -/
theorem pos_or_neg_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) (h0 : ∀ p, f p ≠ 0) :
    (∀ p, 0 < f p) ∨ (∀ p, f p < 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hcon
  obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ q)
    hf.continuousOn ⟨hp, hq⟩
  exact h0 r hr

end Inversion


/-! ## The main theorem -/

section Main

variable {R Z : ℝ → ℝ → ℝ} {s : Space → ℝ} {B : Space → Space} {U : Set Space} {c : ℝ}

/-- **Regular level tori are field tori** (paper, Proposition [regular], windings `(1, 0)`).

`K (u, φ) = cylPoint (R u φ) φ (Z u φ)` is a `C²` doubly `2π`-periodic immersed torus in
`{R > 0}`, inside an open set `U` on which `B` is `C¹` and divergence-free and `s` is a `C²`
first integral, with `s ∘ K` constant and `∇s ≠ 0` on the torus, and `B_φ ≠ 0` on the torus.
The sections wind once about a continuous periodic reference point, with no winding in `φ`
(`PoloidalAngle`). Then the period `P` of `λ = ⟪∇s / |∇s|² × B, ·⟫` along the sections is
nonzero, and after reparametrising `u` the same surface is a field torus (`IotaOnTorus`) with
rotational transform `ι = −Q / P`, `Q` the period of `λ` along `u = 0`. -/
theorem fieldTorus_of_regular_level {R₀ Z₀ : ℝ → ℝ} {Θ : ℝ → ℝ → ℝ}
    (hT : PeriodicC2Torus R Z) (hpos : ∀ u φ, 0 < R u φ)
    (himm : ∀ p, cross (fderiv ℝ (torusMap R Z) p (1, 0)) (fderiv ℝ (torusMap R Z) p (0, 1)) ≠ 0)
    (hUo : IsOpen U) (hKU : ∀ p, torusMap R Z p ∈ U) (hB : ContDiffOn ℝ 1 B U)
    (hdiv : ∀ x ∈ U, fieldDiv B x = 0) (hs : ContDiffOn ℝ 2 s U)
    (hBs : ∀ x ∈ U, ⟪B x, ∇ s x⟫ = 0) (hsK : ∀ p, s (torusMap R Z p) = c)
    (hds : ∀ p, ∇ s (torusMap R Z p) ≠ 0) (hφ : ∀ p, ⟪B (torusMap R Z p), ePhi p.2⟫ ≠ 0)
    (hΘ : PoloidalAngle R Z R₀ Z₀ Θ) :
    poloidalPeriod (Wfield s B) R Z 0 ≠ 0 ∧
    ∃ R' Z' : ℝ → ℝ → ℝ,
      IotaOnTorus B R' Z'
        (-(toroidalPeriod (Wfield s B) R Z 0 / poloidalPeriod (Wfield s B) R Z 0)) ∧
      (∀ θ φ, ∃ u, R' θ φ = R u φ ∧ Z' θ φ = Z u φ) ∧
      (∀ u φ, ∃ θ, R u φ = R' θ φ ∧ Z u φ = Z' θ φ) := by
  have hKU' : ∀ p, torusMap R Z p ∈ regSet s U := fun p => ⟨hKU p, hds p⟩
  have hWc : ∀ p, ContinuousAt (Wfield s B) (torusMap R Z p) :=
    continuousAt_of_contDiffOn_torus (isOpen_regSet hs hUo) (contDiffOn_Wfield hs hUo hB) hKU'
  obtain ⟨χ, hχ⟩ := exists_regular_potential hT hUo hB hdiv hs hBs hKU hsK hds
  have hform := hT.continuous_torusForm hWc
  have hlam1c : Continuous fun p => torusForm (Wfield s B) R Z p (1, 0) :=
    hform.clm_apply continuous_const
  have hpt := regular_pointwise hT hUo hs hBs hKU hsK hds himm hφ
  have hlam1 : ∀ p, torusForm (Wfield s B) R Z p (1, 0) ≠ 0 := fun p =>
    (hpt p).choose_spec.choose_spec.2.2
  have h2π : 0 < 2 * π := by positivity
  have hlc : Continuous fun u : ℝ => torusForm (Wfield s B) R Z (u, 0) (1, 0) :=
    hlam1c.comp (by fun_prop)
  have hkpos : ∀ p, 0 < 2 * π / poloidalPeriod (Wfield s B) R Z 0 *
      torusForm (Wfield s B) R Z p (1, 0) := by
    rcases pos_or_neg_of_continuous hlam1c hlam1 with hp | hn
    · have hP : 0 < poloidalPeriod (Wfield s B) R Z 0 :=
        intervalIntegral.intervalIntegral_pos_of_pos (hlc.intervalIntegrable _ _)
          (fun u => hp _) h2π
      exact fun p => mul_pos (div_pos h2π hP) (hp p)
    · have hP : poloidalPeriod (Wfield s B) R Z 0 < 0 := by
        have := intervalIntegral.intervalIntegral_pos_of_pos
          (f := fun u => -torusForm (Wfield s B) R Z (u, 0) (1, 0))
          (hlc.neg.intervalIntegrable 0 (2 * π)) (fun u => neg_pos.mpr (hn (u, 0))) h2π
        rw [intervalIntegral.integral_neg] at this
        rw [poloidalPeriod]
        linarith
      exact fun p => mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg h2π hP) (hn p)
  have hP0 : poloidalPeriod (Wfield s B) R Z 0 ≠ 0 := by
    intro h0
    have := hkpos 0
    rw [h0, div_zero, zero_mul] at this
    exact lt_irrefl 0 this
  refine ⟨hP0, ?_⟩
  set P := poloidalPeriod (Wfield s B) R Z 0 with hPdef
  set Q := toroidalPeriod (Wfield s B) R Z 0 with hQdef
  set k := 2 * π / P with hkdef
  set ι := -(Q / P) with hιdef
  have hk0 : k ≠ 0 := div_ne_zero h2π.ne' hP0
  have hθ : ∀ p, HasFDerivAt (fun p : ℝ × ℝ => k * χ p + ι * p.2)
      (k • torusForm (Wfield s B) R Z p + ι • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p =>
    ((hχ p).const_mul k).add (hasFDerivAt_snd.const_mul ι)
  have hDc : Continuous fun p =>
      k • torusForm (Wfield s B) R Z p + ι • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (hform.const_smul k).add continuous_const
  have hDpos : ∀ p, 0 <
      (k • torusForm (Wfield s B) R Z p + ι • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) :=
    fun p => by simpa using hkpos p
  have hχθ : ∀ u φ, χ (u + 2 * π, φ) = χ (u, φ) + P := fun u φ =>
    hT.torusPotential_add_θ hWc hχ u φ 0
  have hχφ : ∀ u φ, χ (u, φ + 2 * π) = χ (u, φ) + Q := fun u φ =>
    hT.torusPotential_add_φ hWc hχ u φ 0
  have hper : ∀ u φ, k * χ (u + 2 * π, φ) + ι * φ = k * χ (u, φ) + ι * φ + 2 * π :=
    fun u φ => by
      rw [hχθ, hkdef]
      field_simp
      ring
  have hperφ : ∀ u φ, k * χ (u, φ + 2 * π) + ι * (φ + 2 * π) = k * χ (u, φ) + ι * φ :=
    fun u φ => by
      rw [hχφ, hkdef, hιdef]
      field_simp
      ring
  obtain ⟨H, hH, hH2, hderiv⟩ := exists_angle_homeomorph hθ hDc hDpos hper
  have hsθ : ∀ θ φ, H.symm (θ + 2 * π, φ) = H.symm (θ, φ) + (2 * π, 0) := fun θ φ => by
    have h := H.apply_symm_apply (θ, φ)
    generalize H.symm (θ, φ) = q at h ⊢
    obtain ⟨u, ψ⟩ := q
    rw [hH] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    rw [H.symm_apply_eq, hH]
    simp only [Prod.mk_add_mk, add_zero]
    rw [hper, h1]
  have hsφ : ∀ θ φ, H.symm (θ, φ + 2 * π) = H.symm (θ, φ) + (0, 2 * π) := fun θ φ => by
    have h := H.apply_symm_apply (θ, φ)
    generalize H.symm (θ, φ) = q at h ⊢
    obtain ⟨u, ψ⟩ := q
    rw [hH] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    rw [H.symm_apply_eq, hH]
    simp only [Prod.mk_add_mk, add_zero]
    rw [hperφ, h1]
  have hK' : ∀ θ φ, cylPoint (R (H.symm (θ, φ)).1 (H.symm (θ, φ)).2) φ
      (Z (H.symm (θ, φ)).1 (H.symm (θ, φ)).2) = torusMap R Z (H.symm (θ, φ)) := fun θ φ => by
    rw [torusMap, hH2]
  refine ⟨fun θ φ => R (H.symm (θ, φ)).1 (H.symm (θ, φ)).2,
    fun θ φ => Z (H.symm (θ, φ)).1 (H.symm (θ, φ)).2, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩,
    ?_, ?_⟩
  · exact hT.contDiff_R.continuous.comp H.symm.continuous
  · exact hT.contDiff_z.continuous.comp H.symm.continuous
  · exact fun θ φ => hpos _ _
  · intro θ φ
    simp only [hsθ, Prod.fst_add, Prod.snd_add, add_zero, hT.per_θ_R]
  · intro θ φ
    simp only [hsθ, Prod.fst_add, Prod.snd_add, add_zero, hT.per_θ_z]
  · intro θ φ
    simp only [hsφ, Prod.fst_add, Prod.snd_add, add_zero, hT.per_φ_R]
  · intro θ φ
    simp only [hsφ, Prod.fst_add, Prod.snd_add, add_zero, hT.per_φ_z]
  · -- the flow
    intro θ φ
    obtain ⟨w, hw, hDw⟩ := hderiv (θ, φ) (ι, 1)
    obtain ⟨a, b, hBab, hb, hl1⟩ := hpt (H.symm (θ, φ))
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one] at hDw
    have hl0 : torusForm (Wfield s B) R Z (H.symm (θ, φ)) (w, 1) = 0 := by
      have : k * torusForm (Wfield s B) R Z (H.symm (θ, φ)) (w, 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hk0
    have hlB : torusForm (Wfield s B) R Z (H.symm (θ, φ)) (a, b) = 0 := by
      change ⟪cross (Yfield s (torusMap R Z (H.symm (θ, φ)))) (B (torusMap R Z (H.symm (θ, φ)))),
        fderiv ℝ (torusMap R Z) (H.symm (θ, φ)) (a, b)⟫ = 0
      rw [clm_pair_apply (fderiv ℝ (torusMap R Z) (H.symm (θ, φ))) a b, ← hBab, real_inner_comm]
      exact inner_cross_self _ _
    rw [clm_pair_apply, smul_eq_mul, smul_eq_mul] at hl0 hlB
    have hab : a = b * w := by
      have h : (a - b * w) * torusForm (Wfield s B) R Z (H.symm (θ, φ)) (1, 0) = 0 := by
        linear_combination hlB - b * hl0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hl1)
    have hvec : fderiv ℝ (torusMap R Z) (H.symm (θ, φ)) (w, 1) =
        b⁻¹ • B (torusMap R Z (H.symm (θ, φ))) := by
      rw [clm_pair_apply, hBab, hab, smul_add, smul_smul, smul_smul, ← mul_assoc,
        inv_mul_cancel₀ hb, one_mul]
    refine ⟨b⁻¹, ?_⟩
    have hfun : (fun t => cylPoint (R (H.symm (θ + t * ι, φ + t)).1 (H.symm (θ + t * ι, φ + t)).2)
        (φ + t) (Z (H.symm (θ + t * ι, φ + t)).1 (H.symm (θ + t * ι, φ + t)).2)) =
        fun t : ℝ => torusMap R Z (H.symm ((θ, φ) + t • (ι, 1))) := by
      funext t
      rw [hK']
      congr 2
      simp
    rw [hfun, hK', ← hvec]
    have hKd : HasFDerivAt (torusMap R Z) (fderiv ℝ (torusMap R Z) (H.symm (θ, φ)))
        (H.symm ((θ, φ) + (0 : ℝ) • (ι, 1))) := by
      rw [zero_smul, add_zero]
      exact (hT.contDiff_torusMap.differentiable (by norm_num) _).hasFDerivAt
    exact hKd.comp_hasDerivAt (0 : ℝ) hw
  · -- the poloidal angle
    refine ⟨R₀, Z₀, fun θ φ => Θ (H.symm (θ, φ)).1 (H.symm (θ, φ)).2, hΘ.continuous_R₀,
      hΘ.continuous_z₀, hΘ.per_R₀, hΘ.per_z₀, hΘ.continuous.comp H.symm.continuous,
      fun θ φ => ?_, fun θ φ => ?_, fun θ φ => ?_⟩
    · obtain ⟨r, hr, h1, h2⟩ := hΘ.polar (H.symm (θ, φ)).1 (H.symm (θ, φ)).2
      rw [hH2] at h1 h2
      refine ⟨r, hr, ?_, ?_⟩
      · simp only [hH2]; exact h1
      · simp only [hH2]; exact h2
    · simp only [hsθ, Prod.fst_add, Prod.snd_add, add_zero, hΘ.wind_θ]
    · simp only [hsφ, Prod.fst_add, Prod.snd_add, add_zero, hΘ.wind_φ]
  · intro θ φ
    exact ⟨(H.symm (θ, φ)).1, by simp only [hH2], by simp only [hH2]⟩
  · intro u φ
    have h : H.symm (k * χ (u, φ) + ι * φ, φ) = (u, φ) := by
      rw [H.symm_apply_eq, hH]
    exact ⟨k * χ (u, φ) + ι * φ, by simp only [h], by simp only [h]⟩

end Main


/-! ## Any orientation and any toroidal winding of the sections -/

section Winding

theorem per_int {f : ℝ → ℝ → ℝ} (hf : ∀ u φ, f (u + 2 * π) φ = f u φ) (m : ℤ) (u φ : ℝ) :
    f (u + m * (2 * π)) φ = f u φ :=
  (Function.Periodic.int_mul (c := 2 * π) (f := fun u => f u φ) (fun u => hf u φ) m) u

theorem quasi_int {f : ℝ → ℝ} {d : ℝ} (hf : ∀ u, f (u + 2 * π) = f u + d) (m : ℤ) (u : ℝ) :
    f (u + m * (2 * π)) = f u + m * d := by
  have h2π : (2 * π) ≠ 0 := by positivity
  have hp : Function.Periodic (fun u => f u - d / (2 * π) * u) (2 * π) := fun u => by
    simp only [hf]
    field_simp
    ring
  have := hp.int_mul m u
  rw [mul_add, show d / (2 * π) * (m * (2 * π)) = m * d by field_simp] at this
  linarith

theorem cross_smul_smul_add (a b : ℝ) (u v : Space) :
    cross (a • u) (b • u + v) = a • cross u v := by
  ext i
  fin_cases i <;> simp [cross, cross_apply, -mul_eq_mul_left_iff] <;> ring

variable {R Z : ℝ → ℝ → ℝ} {s : Space → ℝ} {B : Space → Space} {U : Set Space} {c : ℝ}

/-- **Regular level tori are field tori** (paper, Proposition [regular]; winding-number form).

As `fieldTorus_of_regular_level`, but each section `u ↦ (R, Z)(u, φ)` is only assumed to wind
`ε = ±1` times about the continuous periodic reference point `(R₀, Z₀)(φ)`, and the polar angle
may wind `h ∈ ℤ` times in `φ`. After the reparametrisation `u = ε ũ − ε h φ` of the paper's
proof and the construction of `fieldTorus_of_regular_level`, the same surface is a field torus
with rotational transform `ι = h − ε Q / P`, where `P`, `Q` are the periods of
`λ = ⟪∇s / |∇s|² × B, ·⟫` in the original parametrisation. -/
theorem fieldTorus_of_regular_level_winding {R₀ Z₀ : ℝ → ℝ} {Θ : ℝ → ℝ → ℝ} {ε h : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hT : PeriodicC2Torus R Z) (hpos : ∀ u φ, 0 < R u φ)
    (himm : ∀ p, cross (fderiv ℝ (torusMap R Z) p (1, 0)) (fderiv ℝ (torusMap R Z) p (0, 1)) ≠ 0)
    (hUo : IsOpen U) (hKU : ∀ p, torusMap R Z p ∈ U) (hB : ContDiffOn ℝ 1 B U)
    (hdiv : ∀ x ∈ U, fieldDiv B x = 0) (hs : ContDiffOn ℝ 2 s U)
    (hBs : ∀ x ∈ U, ⟪B x, ∇ s x⟫ = 0) (hsK : ∀ p, s (torusMap R Z p) = c)
    (hds : ∀ p, ∇ s (torusMap R Z p) ≠ 0) (hφ : ∀ p, ⟪B (torusMap R Z p), ePhi p.2⟫ ≠ 0)
    (hR₀ : Continuous R₀) (hZ₀ : Continuous Z₀) (hpR₀ : ∀ φ, R₀ (φ + 2 * π) = R₀ φ)
    (hpZ₀ : ∀ φ, Z₀ (φ + 2 * π) = Z₀ φ) (hΘc : Continuous fun p : ℝ × ℝ => Θ p.1 p.2)
    (hpolar : ∀ u φ, ∃ r, 0 < r ∧ R u φ - R₀ φ = r * cos (Θ u φ) ∧
      Z u φ - Z₀ φ = r * sin (Θ u φ))
    (hwθ : ∀ u φ, Θ (u + 2 * π) φ = Θ u φ + ε * (2 * π))
    (hwφ : ∀ u φ, Θ u (φ + 2 * π) = Θ u φ + h * (2 * π)) :
    poloidalPeriod (Wfield s B) R Z 0 ≠ 0 ∧
    ∃ R' Z' : ℝ → ℝ → ℝ,
      IotaOnTorus B R' Z'
        (h - ε * (toroidalPeriod (Wfield s B) R Z 0 / poloidalPeriod (Wfield s B) R Z 0)) ∧
      (∀ θ φ, ∃ u, R' θ φ = R u φ ∧ Z' θ φ = Z u φ) ∧
      (∀ u φ, ∃ θ, R u φ = R' θ φ ∧ Z u φ = Z' θ φ) := by
  have hε2 : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε0 : (ε : ℝ) ≠ 0 := by rintro h0; rw [h0, zero_mul] at hε2; exact zero_ne_one hε2
  -- the linear reparametrisation `A (ũ, φ) = (ε ũ − ε h φ, φ)`
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((ε : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    ((ε : ℝ) * h) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hAdef
  have hA : ∀ p, A p = (ε * p.1 - ε * h * p.2, p.2) := fun p => by
    simp [hAdef, smul_eq_mul, mul_assoc]
  set R1 : ℝ → ℝ → ℝ := fun a b => R (ε * a - ε * h * b) b with hR1
  set Z1 : ℝ → ℝ → ℝ := fun a b => Z (ε * a - ε * h * b) b with hZ1
  have hK1 : torusMap R1 Z1 = torusMap R Z ∘ A := funext fun p => by
    simp only [Function.comp_apply, hA, torusMap, hR1, hZ1]
  have hθarg : ∀ a b : ℝ, ε * (a + 2 * π) - ε * h * b = (ε * a - ε * h * b) + ε * (2 * π) :=
    fun a b => by ring
  have hφarg : ∀ a b : ℝ, ε * a - ε * h * (b + 2 * π) =
      (ε * a - ε * h * b) + ((-(ε * h) : ℤ) : ℝ) * (2 * π) := fun a b => by push_cast; ring
  have hT1 : PeriodicC2Torus R1 Z1 := by
    refine ⟨hT.contDiff_R.comp A.contDiff, hT.contDiff_z.comp A.contDiff, fun a b => ?_,
      fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · simp only [hR1]; rw [hθarg, per_int hT.per_θ_R]
    · simp only [hZ1]; rw [hθarg, per_int hT.per_θ_z]
    · simp only [hR1]; rw [hφarg, per_int hT.per_θ_R, hT.per_φ_R]
    · simp only [hZ1]; rw [hφarg, per_int hT.per_θ_z, hT.per_φ_z]
  have hKd : ∀ p, DifferentiableAt ℝ (torusMap R Z) p := fun p =>
    hT.contDiff_torusMap.differentiable (by norm_num) p
  have hfd : ∀ p, fderiv ℝ (torusMap R1 Z1) p = (fderiv ℝ (torusMap R Z) (A p)).comp A :=
    fun p => by
      rw [hK1, fderiv_comp p (hKd (A p)) A.differentiableAt, A.fderiv]
  have hA10 : A (1, 0) = ((ε : ℝ), 0) := by rw [hA]; ext <;> simp
  have hA01 : A (0, 1) = (-(ε * h : ℝ), 1) := by rw [hA]; ext <;> simp
  have himm1 : ∀ p, cross (fderiv ℝ (torusMap R1 Z1) p (1, 0))
      (fderiv ℝ (torusMap R1 Z1) p (0, 1)) ≠ 0 := fun p => by
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hA10, hA01,
      clm_pair_apply _ (ε : ℝ) 0, clm_pair_apply _ (-(ε * h : ℝ)) 1, zero_smul, add_zero,
      one_smul, cross_smul_smul_add]
    exact smul_ne_zero hε0 (himm (A p))
  have hKA : ∀ p, torusMap R1 Z1 p = torusMap R Z (A p) := fun p => by rw [hK1]; rfl
  have hA2 : ∀ p, (A p).2 = p.2 := fun p => by rw [hA]
  -- the reference angle in the new parameters
  set Θ1 : ℝ → ℝ → ℝ := fun a b => Θ (ε * a - ε * h * b) b with hΘ1
  have hΘq : ∀ (m : ℤ) u φ, Θ (u + m * (2 * π)) φ = Θ u φ + m * (ε * (2 * π)) :=
    fun m u φ => quasi_int (f := fun u => Θ u φ) (fun u => hwθ u φ) m u
  have hPA : PoloidalAngle R1 Z1 R₀ Z₀ Θ1 := by
    refine ⟨hR₀, hZ₀, hpR₀, hpZ₀, hΘc.comp A.continuous, fun a b => hpolar _ b,
      fun a b => ?_, fun a b => ?_⟩
    · simp only [hΘ1]
      rw [hθarg, hΘq]
      linear_combination (2 * π) * hε2
    · simp only [hΘ1]
      rw [hφarg, hwφ, hΘq]
      push_cast
      linear_combination (-(h : ℝ) * (2 * π)) * hε2
  obtain ⟨hP1, R', Z', hI, hS1, hS2⟩ := fieldTorus_of_regular_level hT1
    (fun a b => hpos _ _) himm1 hUo (fun p => by rw [hKA]; exact hKU _) hB hdiv hs hBs
    (fun p => by rw [hKA]; exact hsK _) (fun p => by rw [hKA]; exact hds _)
    (fun p => by rw [hKA, ← hA2 p]; exact hφ _) hPA
  -- the periods of the reparametrised torus
  have hKU' : ∀ p, torusMap R Z p ∈ regSet s U := fun p => ⟨hKU p, hds p⟩
  have hWc : ∀ p, ContinuousAt (Wfield s B) (torusMap R Z p) :=
    continuousAt_of_contDiffOn_torus (isOpen_regSet hs hUo) (contDiffOn_Wfield hs hUo hB) hKU'
  have hWc1 : ∀ p, ContinuousAt (Wfield s B) (torusMap R1 Z1 p) := fun p => by
    rw [hKA]; exact hWc _
  obtain ⟨χ, hχ⟩ := exists_regular_potential hT hUo hB hdiv hs hBs hKU hsK hds
  have hχ1 : ∀ p, HasFDerivAt (χ ∘ A) (torusForm (Wfield s B) R1 Z1 p) p := fun p => by
    have e : torusForm (Wfield s B) R1 Z1 p = (torusForm (Wfield s B) R Z (A p)).comp A := by
      rw [torusForm, torusForm, hfd, hKA, ContinuousLinearMap.comp_assoc]
    rw [e]
    exact (hχ (A p)).comp p A.hasFDerivAt
  set P := poloidalPeriod (Wfield s B) R Z 0 with hPdef
  set Q := toroidalPeriod (Wfield s B) R Z 0 with hQdef
  have hχq : ∀ (m : ℤ) u φ, χ (u + m * (2 * π), φ) = χ (u, φ) + m * P := fun m u φ =>
    quasi_int (f := fun u => χ (u, φ)) (fun u => hT.torusPotential_add_θ hWc hχ u φ 0) m u
  have hP1eq : poloidalPeriod (Wfield s B) R1 Z1 0 = ε * P := by
    have h1 := hT1.torusPotential_add_θ hWc1 hχ1 0 0 0
    have h2 := hχq ε 0 0
    simp only [Function.comp_apply, hA, zero_add, mul_zero, sub_zero] at h1 h2
    linarith
  have hQ1eq : toroidalPeriod (Wfield s B) R1 Z1 0 = Q - ε * h * P := by
    have h1 := hT1.torusPotential_add_φ hWc1 hχ1 0 0 0
    have h2 := hχq (-(ε * h)) 0 0
    have h3 := hT.torusPotential_add_φ hWc hχ (-(ε * h) * (2 * π)) 0 0
    simp only [Function.comp_apply, hA, zero_add, mul_zero, sub_zero, zero_sub] at h1 h2 h3
    push_cast at h2
    rw [show -(ε * h * (2 * π) : ℝ) = -(ε * h) * (2 * π) by ring] at h1
    linarith
  have hP0 : P ≠ 0 := by
    intro h0; apply hP1; rw [hP1eq, h0, mul_zero]
  refine ⟨hP0, R', Z', ?_, fun θ φ => ?_, fun u φ => ?_⟩
  · have hι : -(toroidalPeriod (Wfield s B) R1 Z1 0 / poloidalPeriod (Wfield s B) R1 Z1 0) =
        h - ε * (Q / P) := by
      rw [hP1eq, hQ1eq]
      field_simp
      linear_combination Q * hε2
    rw [← hι]
    exact hI
  · obtain ⟨a, h1, h2⟩ := hS1 θ φ
    exact ⟨_, h1, h2⟩
  · obtain ⟨θ, h1, h2⟩ := hS2 (ε * u + h * φ) φ
    have e : (ε : ℝ) * (ε * u + h * φ) - ε * h * φ = u := by linear_combination u * hε2
    refine ⟨θ, ?_, ?_⟩
    · rw [← h1]; simp only [hR1, e]
    · rw [← h2]; simp only [hZ1, e]

end Winding

end PlasmaLean.Forms
