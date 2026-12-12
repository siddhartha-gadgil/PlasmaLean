/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.FormCalculus

/-!
# The rank identity of weak quasisymmetry, exact and quantitative

Source: the research note *Period integrals and the rigidity of vacuum quasisymmetry*
(`sources/period-rigidity.pdf`, 12 December 2026), Section 1; assessment note N-219.

For a field `B` put `q = |B|²`, `p = B · ∇q`, `w = B · ∇p` and
`R(B) = ∇q · (∇p × ∇w)`, the coefficient of the three-form `dq ∧ dp ∧ dw` (`rankForm`).

## Results

* `tripleDet_smul`: for vectors `a, b, c, u` of three-space,
  `⟪a, b × c⟫ u = ⟪u, a⟫ (b × c) + ⟪u, b⟫ (c × a) + ⟪u, c⟫ (a × b)`.
* `abs_tripleDet_mul_norm_le`: hence
  `|⟪a, b × c⟫| ‖u‖ ≤ |⟪u, a⟫| ‖b‖ ‖c‖ + |⟪u, b⟫| ‖c‖ ‖a‖ + |⟪u, c⟫| ‖a‖ ‖b‖`.
* `along_sub_along`: the commutator of derivatives along vector fields,
  `V(W f) − W(V f) = [V, W] f`, for `f` of class `C²`.
* `WeakQS.rankForm_eq_zero` (**the rank identity**, note §1): if `B` is weakly quasisymmetric on
  an open set `T` (generator `ξ`, potential `ψ`), divergence-free and `C³` there, with `ψ` of
  class `C²`, then `R(B) = 0` on `T`. The proof: `ξ` annihilates `q` by quasisymmetry, and
  `p`, `w` because `[ξ, B] = 0`; a nonzero vector annihilated by three covectors forces their
  wedge to vanish.
* `not_weakQS_of_rankForm_ne_zero` (local obstruction): `R(B)(x₀) ≠ 0` excludes weak
  quasisymmetry on every open set containing `x₀`, for every generator and potential.
* `abs_rankForm_mul_norm_le`, `abs_rankForm_mul_norm_le_max` (**quantitative form**, not in
  the note): for any vector field `ξ`
  whatsoever, at every point,
  `|R(B)| ‖ξ‖ ≤ |ξ q| ‖∇p‖ ‖∇w‖ + |ξ p| ‖∇w‖ ‖∇q‖ + |ξ w| ‖∇q‖ ‖∇p‖`.
  Where `R(B) ≠ 0`, every candidate generator of unit size has a quasisymmetry defect in
  `(ξ q, ξ p, ξ w)` bounded below by `|R(B)|` divided by the gradient products. Together with
  `along_xi_p_eq` (`ξ p = B(ξ q) + [ξ, B] q`), this turns the exact obstruction into a lower
  bound on the defect of any approximate weak quasisymmetry, which is what limits the horizon of
  confinement certificates built on an approximately conserved quasisymmetric momentum.

Not formalized here: the first half of the exterior rigidity theorem (Sections 10–15; the
second half is `QSAxisObstruction`), which needs real
analyticity of harmonic fields, multipole expansions and the analysis on the complex null cone.
-/

open scoped RealInnerProductSpace
open InnerProductSpace WithLp

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.QSRank

open PlasmaLean.Vacuum

/-! ## Linear algebra -/

/-- The scalar triple product `⟪a, b × c⟫`, the determinant with rows `a, b, c`. -/
def tripleDet (a b c : Space) : ℝ := ⟪a, cross b c⟫

/-- **Triple-product expansion.** `⟪a, b × c⟫ u = ⟪u, a⟫ (b × c) + ⟪u, b⟫ (c × a) +
⟪u, c⟫ (a × b)`. -/
theorem tripleDet_smul (a b c u : Space) :
    tripleDet a b c • u =
      ⟪u, a⟫ • cross b c + ⟪u, b⟫ • cross c a + ⟪u, c⟫ • cross a b := by
  ext i
  fin_cases i <;>
    simp [tripleDet, cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- **Quantitative annihilator bound.** If `u` nearly annihilates `a, b, c`, the triple
product is small: `|⟪a, b × c⟫| ‖u‖ ≤ |⟪u, a⟫| ‖b‖ ‖c‖ + |⟪u, b⟫| ‖c‖ ‖a‖ + |⟪u, c⟫| ‖a‖ ‖b‖`. -/
theorem abs_tripleDet_mul_norm_le (a b c u : Space) :
    |tripleDet a b c| * ‖u‖ ≤
      |⟪u, a⟫| * (‖b‖ * ‖c‖) + |⟪u, b⟫| * (‖c‖ * ‖a‖) + |⟪u, c⟫| * (‖a‖ * ‖b‖) := by
  have h := congrArg norm (tripleDet_smul a b c u)
  rw [norm_smul, Real.norm_eq_abs] at h
  rw [h]
  refine (norm_add₃_le).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  gcongr <;> exact norm_cross_le _ _

/-- **Exact annihilator.** A nonzero vector annihilated by `a, b, c` forces `⟪a, b × c⟫ = 0`. -/
theorem tripleDet_eq_zero_of_inner_eq_zero {a b c u : Space} (hu : u ≠ 0)
    (ha : ⟪u, a⟫ = 0) (hb : ⟪u, b⟫ = 0) (hc : ⟪u, c⟫ = 0) : tripleDet a b c = 0 := by
  have h := tripleDet_smul a b c u
  rw [ha, hb, hc] at h
  simp only [zero_smul, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_right hu

/-! ## Derivatives along vector fields -/

/-- The derivative `V f` of a scalar field `f` along a vector field `V`. -/
def along (V : Space → Space) (f : Space → ℝ) (x : Space) : ℝ := fderiv ℝ f x (V x)

/-- The derivative along `V` is the inner product with the gradient. -/
theorem along_eq_inner (V : Space → Space) (f : Space → ℝ) (x : Space) :
    along V f x = ⟪V x, gradient f x⟫ := by
  rw [along, real_inner_comm, gradient, toDual_symm_apply]

/-- **Commutator of derivatives along vector fields.** For `f` of class `C²` at `x` and `V, W`
differentiable at `x`: `V(W f) − W(V f) = [V, W] f` at `x`, with Mathlib's
`[V, W] = DW · V − DV · W`. -/
theorem along_sub_along {V W : Space → Space} {f : Space → ℝ} {x : Space}
    (hf : ContDiffAt ℝ 2 f x) (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    along V (along W f) x - along W (along V f) x =
      fderiv ℝ f x (VectorField.lieBracket ℝ V W x) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsym : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hWf : HasFDerivAt (fun y => fderiv ℝ f y (W y))
      ((fderiv ℝ f x).comp (fderiv ℝ W x) + (fderiv ℝ (fderiv ℝ f) x).flip (W x)) x :=
    hdf.hasFDerivAt.clm_apply hW.hasFDerivAt
  have hVf : HasFDerivAt (fun y => fderiv ℝ f y (V y))
      ((fderiv ℝ f x).comp (fderiv ℝ V x) + (fderiv ℝ (fderiv ℝ f) x).flip (V x)) x :=
    hdf.hasFDerivAt.clm_apply hV.hasFDerivAt
  have e1 : along V (along W f) x =
      fderiv ℝ f x (fderiv ℝ W x (V x)) + fderiv ℝ (fderiv ℝ f) x (V x) (W x) := by
    change fderiv ℝ (fun y => fderiv ℝ f y (W y)) x (V x) = _
    rw [hWf.fderiv]
    simp
  have e2 : along W (along V f) x =
      fderiv ℝ f x (fderiv ℝ V x (W x)) + fderiv ℝ (fderiv ℝ f) x (W x) (V x) := by
    change fderiv ℝ (fun y => fderiv ℝ f y (V y)) x (W x) = _
    rw [hVf.fderiv]
    simp
  rw [e1, e2, VectorField.lieBracket_eq, map_sub, hsym (V x) (W x)]
  ring

/-! ## The rank form -/

/-- `q = |B|²`. -/
def qB (B : Space → Space) (x : Space) : ℝ := ‖B x‖ ^ 2

/-- `p = B · ∇q`. -/
def pB (B : Space → Space) : Space → ℝ := along B (qB B)

/-- `w = B · ∇p`. -/
def wB (B : Space → Space) : Space → ℝ := along B (pB B)

/-- The coefficient `R(B) = ∇q · (∇p × ∇w)` of the three-form `dq ∧ dp ∧ dw` (note, eq. (2)). -/
def rankForm (B : Space → Space) (x : Space) : ℝ :=
  tripleDet (gradient (qB B) x) (gradient (pB B) x) (gradient (wB B) x)

/-- **Quantitative rank bound** (holds for every vector field `ξ`, no hypotheses):
`|R(B)| ‖ξ‖ ≤ |ξ q| ‖∇p‖ ‖∇w‖ + |ξ p| ‖∇w‖ ‖∇q‖ + |ξ w| ‖∇q‖ ‖∇p‖`. -/
theorem abs_rankForm_mul_norm_le (B ξ : Space → Space) (x : Space) :
    |rankForm B x| * ‖ξ x‖ ≤
      |along ξ (qB B) x| * (‖gradient (pB B) x‖ * ‖gradient (wB B) x‖) +
      |along ξ (pB B) x| * (‖gradient (wB B) x‖ * ‖gradient (qB B) x‖) +
      |along ξ (wB B) x| * (‖gradient (qB B) x‖ * ‖gradient (pB B) x‖) := by
  simp only [along_eq_inner]
  exact abs_tripleDet_mul_norm_le _ _ _ _

/-- The gradient-product weight `G = ‖∇p‖ ‖∇w‖ + ‖∇w‖ ‖∇q‖ + ‖∇q‖ ‖∇p‖`. -/
def rankWeight (B : Space → Space) (x : Space) : ℝ :=
  ‖gradient (pB B) x‖ * ‖gradient (wB B) x‖ + ‖gradient (wB B) x‖ * ‖gradient (qB B) x‖ +
    ‖gradient (qB B) x‖ * ‖gradient (pB B) x‖

/-- **Lower bound on the quasisymmetry defect.** For every vector field `ξ`, the largest of the
defects `ξ q`, `ξ p`, `ξ w` at `x`, times `G`, is at least `|R(B)(x)| ‖ξ(x)‖`. Where
`R(B)(x) ≠ 0`, no generator of unit size makes all three defects small. -/
theorem abs_rankForm_mul_norm_le_max (B ξ : Space → Space) (x : Space) :
    |rankForm B x| * ‖ξ x‖ ≤
      max (max |along ξ (qB B) x| |along ξ (pB B) x|) |along ξ (wB B) x| * rankWeight B x := by
  refine (abs_rankForm_mul_norm_le B ξ x).trans ?_
  set M := max (max |along ξ (qB B) x| |along ξ (pB B) x|) |along ξ (wB B) x|
  have h1 : |along ξ (qB B) x| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : |along ξ (pB B) x| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : |along ξ (wB B) x| ≤ M := le_max_right _ _
  rw [rankWeight, mul_add, mul_add]
  gcongr

section Regularity

variable {B : Space → Space} {T : Set Space}

theorem qB_contDiffOn (hB : ContDiffOn ℝ 3 B T) : ContDiffOn ℝ 3 (qB B) T := by
  have : (qB B) = fun x => ⟪B x, B x⟫ := by
    funext x; simp [qB]
  rw [this]
  exact hB.inner ℝ hB

theorem along_contDiffOn {V : Space → Space} {f : Space → ℝ} {n : ℕ} (hT : IsOpen T)
    (hf : ContDiffOn ℝ (n + 1) f T) (hV : ContDiffOn ℝ n V T) :
    ContDiffOn ℝ n (along V f) T := by
  intro x hx
  have hfx : ContDiffAt ℝ (n + 1) f x := hf.contDiffAt (hT.mem_nhds hx)
  have hd : ContDiffAt ℝ n (fderiv ℝ f) x := hfx.fderiv_right (by simp)
  exact (hd.clm_apply (hV.contDiffAt (hT.mem_nhds hx))).contDiffWithinAt

theorem pB_contDiffOn (hT : IsOpen T) (hB : ContDiffOn ℝ 3 B T) : ContDiffOn ℝ 2 (pB B) T :=
  along_contDiffOn (n := 2) hT (qB_contDiffOn hB) (hB.of_le (by norm_num))

theorem wB_contDiffOn (hT : IsOpen T) (hB : ContDiffOn ℝ 3 B T) : ContDiffOn ℝ 1 (wB B) T :=
  along_contDiffOn (n := 1) hT (pB_contDiffOn hT hB) (hB.of_le (by norm_num))

end Regularity

/-- On an open set where `V f` vanishes identically, its derivative along any field vanishes. -/
theorem along_along_eq_zero {V W : Space → Space} {f : Space → ℝ} {T : Set Space}
    (hT : IsOpen T) (h0 : ∀ y ∈ T, along V f y = 0) {x : Space} (hx : x ∈ T) :
    along W (along V f) x = 0 := by
  have hev : along V f =ᶠ[nhds x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hT.mem_nhds hx) h0
  simp [along, hev.fderiv_eq]

/-- `ξ p = B(ξ q) + [ξ, B] q`: the defect of `p` is controlled by the derivative of the defect
of `q` along `B` and by the commutator `[ξ, B]`. -/
theorem along_xi_p_eq {B ξ : Space → Space} {x : Space} (hq : ContDiffAt ℝ 2 (qB B) x)
    (hξ : DifferentiableAt ℝ ξ x) (hB : DifferentiableAt ℝ B x) :
    along ξ (pB B) x =
      along B (along ξ (qB B)) x + fderiv ℝ (qB B) x (VectorField.lieBracket ℝ ξ B x) := by
  have h := along_sub_along hq hξ hB
  rw [pB]
  linarith

/-! ## The rank identity -/

/-- `ξ q = 0` under weak quasisymmetry: `ξ` annihilates `|B|` and hence `|B|²`. -/
theorem _root_.PlasmaLean.Fields.WeakQS.along_qB_eq_zero {B ξ : Space → Space}
    {ψ : Space → ℝ} {T : Set Space}
    (h : WeakQS B ξ ψ T) {x : Space} (hx : x ∈ T) : along ξ (qB B) x = 0 := by
  have hn := (h.normB_diff x hx).hasFDerivAt
  have h0 : fderiv ℝ (fun y => ‖B y‖) x (ξ x) = 0 := h.qs x hx
  change fderiv ℝ (fun y => ‖B y‖ ^ 2) x (ξ x) = 0
  rw [(hn.pow 2).fderiv]
  simp [h0]

/-- **The rank identity** (note §1): a weakly quasisymmetric, divergence-free, `C³` field
on an open set, with `C²` potential, has `R(B) = 0` there. -/
theorem _root_.PlasmaLean.Fields.WeakQS.rankForm_eq_zero {B ξ : Space → Space}
    {ψ : Space → ℝ} {T : Set Space}
    (h : WeakQS B ξ ψ T) (hT : IsOpen T) (hB : ContDiffOn ℝ 3 B T)
    (hdiv : ∀ x ∈ T, fieldDiv B x = 0) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x)
    {x : Space} (hx : x ∈ T) : rankForm B x = 0 := by
  have hBd : ∀ y ∈ T, DifferentiableAt ℝ B y := fun y hy =>
    (hB.contDiffAt (hT.mem_nhds hy)).differentiableAt (by norm_num)
  have hbr : ∀ y ∈ T, VectorField.lieBracket ℝ ξ B y = 0 := fun y hy =>
    h.lieBracket_eq_zero hT hBd hdiv hψ hy
  have hq : ∀ y ∈ T, along ξ (qB B) y = 0 := fun y hy => h.along_qB_eq_zero hy
  have hp : ∀ y ∈ T, along ξ (pB B) y = 0 := by
    intro y hy
    have hc := along_sub_along (f := qB B)
      (((qB_contDiffOn hB).contDiffAt (hT.mem_nhds hy)).of_le (by norm_num))
      (h.xi_diff y hy) (hBd y hy)
    rw [hbr y hy, map_zero, along_along_eq_zero hT hq hy, sub_zero] at hc
    exact hc
  have hw : along ξ (wB B) x = 0 := by
    have hc := along_sub_along (f := pB B)
      ((pB_contDiffOn hT hB).contDiffAt (hT.mem_nhds hx)) (h.xi_diff x hx) (hBd x hx)
    rw [hbr x hx, map_zero, along_along_eq_zero hT hp hx, sub_zero] at hc
    exact hc
  unfold rankForm
  refine tripleDet_eq_zero_of_inner_eq_zero (h.xi_ne x hx) ?_ ?_ ?_
  · rw [← along_eq_inner]; exact hq x hx
  · rw [← along_eq_inner]; exact hp x hx
  · rw [← along_eq_inner]; exact hw

/-- **Local obstruction.** If `R(B)(x₀) ≠ 0`, then on no open set containing `x₀` (where `B` is
`C³` and divergence-free) is `B` weakly quasisymmetric, for any generator and any `C²`
potential. -/
theorem not_weakQS_of_rankForm_ne_zero {B ξ : Space → Space} {ψ : Space → ℝ} {T : Set Space}
    {x₀ : Space} (hR : rankForm B x₀ ≠ 0) (hT : IsOpen T) (hx₀ : x₀ ∈ T)
    (hB : ContDiffOn ℝ 3 B T) (hdiv : ∀ x ∈ T, fieldDiv B x = 0)
    (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) : ¬ WeakQS B ξ ψ T := fun h =>
  hR (h.rankForm_eq_zero hT hB hdiv hψ hx₀)

end PlasmaLean.Fields.QSRank
