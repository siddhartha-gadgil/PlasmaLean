/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.LeadingMultipole
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# Rotation equivariance and the linearized rank form (note §13)

Part of Q-40 (N-219).

* `rankForm_conj`: **equivariance.** For an orientation-preserving linear isometry `ρ`
  (`ρ (a × b) = ρ a × ρ b`), `R(ρ⁻¹ ∘ B ∘ ρ)(x) = R(B)(ρ x)`.
* `tendsto_div_pow_of_vanish`: if `f` is `C¹` near `0` and `f(s, s^j) = 0` for small `s > 0`,
  then `f(s, 0)/s^j → −∂_τ f(0, 0)` (mean value theorem).
* `rankLin B C x = d/dτ R(B + τ C)(x)|₀`, the linearized rank form, and
  `tendsto_rankForm_div`: if `R(A_s + s^j C_s)(x) = 0` for small `s > 0` (jointly smooth
  families), then `R(A_s)(x)/s^j → −dR_{A₀}[C₀](x)`; `rankLin_add`: `dR_B` is additive in
  the direction for fields smooth near `x`. The parameter calculus `PSmoothP`
  generalizes `PSmooth` to a parameter in any normed space.
* `exists_taylor_param`: `u(s y) = Σ_{k<N} s^k p_k(y) + s^N g(s, y)` with `g` jointly smooth
  and `g(0, ·) = p_N` (Hadamard's lemma with parameters).
* `tendsto_order`: **the rank identity at order `j`.** For `B = Σ_k M_k` near infinity with
  multipole fields `M_k` (`mpole`), first nonzero `M_l`, and `R(B) = 0`:
  `R(Σ_{i<j} s^i M_{l+i})(x)/s^j → −dR_{M_l}[M_{l+j}](x)`.
* `rankLin_conj_eq`: hence, if `M_l, …, M_{l+j−1}` are equivariant under a rotation `ρ`,
  `dR_{M_l}[ρ⁻¹ M_{l+j} ρ] = dR_{M_l}[M_{l+j}]` far out. With linearity this puts every
  non-invariant part of `M_{l+j}` into the kernel of `dR_{M_l}`: the input of the algebraic
  core of §13–14.
-/

open scoped RealInnerProductSpace ContDiff
open InnerProductSpace Filter Topology

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.QSRank

open PlasmaLean.Vacuum

/-! ## Equivariance -/

section Equivariance

variable (ρ : Space ≃ₗᵢ[ℝ] Space)

/-- The field `ρ⁻¹ ∘ B ∘ ρ`. -/
def conjField (B : Space → Space) : Space → Space := fun y => ρ.symm (B (ρ y))

theorem fderiv_comp_rot (f : Space → ℝ) (y : Space) :
    fderiv ℝ (fun z => f (ρ z)) y = (fderiv ℝ f (ρ y)).comp (ρ.toContinuousLinearEquiv :
      Space →L[ℝ] Space) :=
  ρ.toContinuousLinearEquiv.comp_right_fderiv (f := f)

theorem along_conj (B : Space → Space) (f : Space → ℝ) (y : Space) :
    along (conjField ρ B) (fun z => f (ρ z)) y = along B f (ρ y) := by
  simp only [along, conjField, fderiv_comp_rot, ContinuousLinearMap.comp_apply]
  simp

theorem qB_conj (B : Space → Space) : qB (conjField ρ B) = fun y => qB B (ρ y) := by
  funext y; simp [qB, conjField]

theorem pB_conj (B : Space → Space) : pB (conjField ρ B) = fun y => pB B (ρ y) := by
  funext y; rw [pB, qB_conj, along_conj]; rfl

theorem wB_conj (B : Space → Space) : wB (conjField ρ B) = fun y => wB B (ρ y) := by
  funext y; rw [wB, pB_conj, along_conj]; rfl

theorem gradient_comp_rot (f : Space → ℝ) (x : Space) :
    gradient (fun z => f (ρ z)) x = ρ.symm (gradient f (ρ x)) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [gradient, toDual_symm_apply, fderiv_comp_rot, ContinuousLinearMap.comp_apply]
  rw [← LinearIsometryEquiv.inner_map_map ρ, LinearIsometryEquiv.apply_symm_apply, gradient,
    toDual_symm_apply]
  rfl

variable {ρ}

theorem tripleDet_symm (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b)) (a b c : Space) :
    tripleDet (ρ.symm a) (ρ.symm b) (ρ.symm c) = tripleDet a b c := by
  have h : cross (ρ.symm b) (ρ.symm c) = ρ.symm (cross b c) := by
    apply ρ.injective
    rw [hρ, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [tripleDet, tripleDet, h, LinearIsometryEquiv.inner_map_map]

/-- **Equivariance of the rank form** under rotations. -/
theorem rankForm_conj (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b)) (B : Space → Space)
    (x : Space) : rankForm (conjField ρ B) x = rankForm B (ρ x) := by
  rw [rankForm, qB_conj, pB_conj, wB_conj, gradient_comp_rot, gradient_comp_rot,
    gradient_comp_rot, tripleDet_symm hρ, rankForm]

end Equivariance

/-! ## Extraction of the first non-invariant order -/

section Extraction

open Set

/-- **A one-variable extraction lemma.** If `f` is `C¹` near `0` and `f(s, s^j) = 0` for small
`s > 0`, then `f(s, 0) / s^j → −∂_τ f(0, 0)`. Proof: the mean value theorem in `τ` on
`[0, s^j]`. -/
theorem tendsto_div_pow_of_vanish {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ 1 f 0) {j : ℕ} (hj : 1 ≤ j)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), f (s, s ^ j) = 0) :
    Tendsto (fun s => f (s, 0) / s ^ j) (𝓝[>] 0) (𝓝 (-(fderiv ℝ f 0 (0, 1)))) := by
  set g : ℝ × ℝ → ℝ := fun z => fderiv ℝ f z (0, 1) with hg
  have hgc : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fderiv ℝ f) 0 := (hf.fderiv_right (m := 0) le_rfl).continuousAt
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.continuousAt.comp h1
  have hdiff : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.1 hgc ε hε
  obtain ⟨δ2, hδ2, h2⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨δ3, hδ3, h3⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h0)
  refine ⟨min (min δ1 δ2) (min δ3 1), by positivity, fun {s} hs hsd => ?_⟩
  simp only [Real.dist_eq, sub_zero, abs_of_pos (show (0:ℝ) < s from hs), lt_min_iff] at hsd
  obtain ⟨⟨hs1, hs2⟩, hs3, hs4⟩ := hsd
  have hs0 : (0 : ℝ) < s := hs
  have hpow : s ^ j ≤ s := pow_le_of_le_one hs0.le hs4.le (by omega)
  have hpos : 0 < s ^ j := pow_pos hs0 j
  have hnorm : ∀ τ ∈ Icc (0 : ℝ) (s ^ j), ‖((s, τ) : ℝ × ℝ)‖ < min δ1 δ2 := fun τ hτ => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0,
      abs_of_nonneg hτ.1, max_lt_iff]
    exact ⟨lt_min hs1 hs2, lt_of_le_of_lt (hτ.2.trans hpow) (lt_min hs1 hs2)⟩
  have hD : ∀ τ ∈ Icc (0 : ℝ) (s ^ j), HasDerivAt (fun t => f (s, t)) (g (s, τ)) τ := by
    intro τ hτ
    have hfd : DifferentiableAt ℝ f (s, τ) := h2 (by
      rw [dist_zero_right]; exact lt_of_lt_of_le (hnorm τ hτ) (min_le_right _ _))
    have hc : HasDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) τ :=
      (hasDerivAt_const τ s).prodMk (hasDerivAt_id τ)
    exact hfd.hasFDerivAt.comp_hasDerivAt τ hc
  obtain ⟨θ, hθ, hθeq⟩ := exists_hasDerivAt_eq_slope (fun t => f (s, t)) (fun t => g (s, t)) hpos
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
  have hz : f (s, s ^ j) = 0 := h3 (by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hs3) hs0
  simp only [hz, sub_zero, zero_sub] at hθeq
  have hθn := hnorm θ (Ioo_subset_Icc_self hθ)
  have := h1 (x := (s, θ)) (by rw [dist_zero_right]; exact lt_of_lt_of_le hθn (min_le_left _ _))
  rw [Real.dist_eq] at this ⊢
  have e : f (s, 0) / s ^ j = -g (s, θ) := by rw [hθeq, neg_div, neg_neg]
  rw [e, show -g (s, θ) - -g 0 = -(g (s, θ) - g 0) by ring, abs_neg]
  exact this

/-- Smooth families with a parameter in a normed space `P`. -/
def PSmoothP {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Φ : P → Space → X) (z : P × Space) : Prop :=
  ContDiffAt ℝ ∞ (fun w : P × Space => Φ w.1 w.2) z

variable {P X Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] {z : P × Space}

theorem PSmoothP.fderiv {Φ : P → Space → X} (h : PSmoothP Φ z) :
    PSmoothP (fun s x => fderiv ℝ (Φ s) x) z := by
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (w : P × Space) (y : Space) => Φ w.1 y)
      (z, z.2) := by
    have e : (Function.uncurry fun (w : P × Space) (y : Space) => Φ w.1 y) =
        (fun w : P × Space => Φ w.1 w.2) ∘ (fun q : (P × Space) × Space => (q.1.1, q.2)) := rfl
    rw [e]
    exact ContDiffAt.comp (z, z.2) h (by fun_prop)
  exact ContDiffAt.fderiv (f := fun (w : P × Space) (y : Space) => Φ w.1 y) (g := fun w => w.2)
    h1 contDiffAt_snd (by simp)

theorem PSmoothP.clm (L : X →L[ℝ] Y) {Φ : P → Space → X} (h : PSmoothP Φ z) :
    PSmoothP (fun s x => L (Φ s x)) z :=
  L.contDiff.contDiffAt.comp z h

theorem PSmoothP.bilinear (L : X →L[ℝ] Y →L[ℝ] Z) {Φ : P → Space → X} {Ψ : P → Space → Y}
    (h₁ : PSmoothP Φ z) (h₂ : PSmoothP Ψ z) : PSmoothP (fun s x => L (Φ s x) (Ψ s x)) z :=
  (L.contDiff.contDiffAt.comp z h₁).clm_apply h₂

theorem PSmoothP.congr {Φ Ψ : P → Space → X} (h : PSmoothP Φ z) (e : ∀ s x, Φ s x = Ψ s x) :
    PSmoothP Ψ z := by
  have : Φ = Ψ := funext fun s => funext fun x => e s x
  exact this ▸ h

theorem PSmoothP.rankForm {B : P → Space → Space} (hB : ∀ᶠ w in 𝓝 z, PSmoothP B w) :
    PSmoothP (fun s x => rankForm (B s) x) z := by
  have hq : ∀ᶠ w in 𝓝 z, PSmoothP (fun s x => qB (B s) x) w := hB.mono fun w hw =>
    (hw.bilinear (innerSL ℝ (E := Space)) hw).congr fun s x => by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]; rfl
  have hp : ∀ᶠ w in 𝓝 z, PSmoothP (fun s x => pB (B s) x) w := (hB.and hq).mono fun w hw =>
    (hw.1.bilinear (ContinuousLinearMap.apply ℝ ℝ) hw.2.fderiv).congr fun _ _ => rfl
  have hw' : PSmoothP (fun s x => wB (B s) x) z :=
    (hB.self_of_nhds.bilinear (ContinuousLinearMap.apply ℝ ℝ) hp.self_of_nhds.fderiv).congr
      fun _ _ => rfl
  have grad : ∀ {f : P → Space → ℝ}, PSmoothP f z → PSmoothP (fun s x => gradient (f s) x) z :=
    fun hf => (hf.fderiv.clm (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
      ).congr fun _ _ => rfl
  exact ((grad hq.self_of_nhds).bilinear (innerSL ℝ (E := Space))
    ((grad hp.self_of_nhds).bilinear crossBilinear (grad hw'))).congr fun _ _ => rfl

/-- The linearized rank form `dR_B[C](x) = d/dτ R(B + τ C)(x)` at `τ = 0`. -/
def rankLin (B C : Space → Space) (x : Space) : ℝ :=
  deriv (fun τ : ℝ => rankForm (fun y => B y + τ • C y) x) 0

/-- **Extraction of the first non-invariant order** (note §13). If `R(A_s + s^j C_s)(x) = 0` for
small `s > 0`, for families `A`, `C` jointly smooth near `(0, x)`, then
`R(A_s)(x) / s^j → −dR_{A₀}[C₀](x)`. -/
theorem tendsto_rankForm_div {A C : ℝ → Space → Space} {x : Space} {j : ℕ} (hj : 1 ≤ j)
    (hA : ∀ᶠ w in 𝓝 ((0 : ℝ), x), ContDiffAt ℝ ∞ (fun w : ℝ × Space => A w.1 w.2) w)
    (hC : ∀ᶠ w in 𝓝 ((0 : ℝ), x), ContDiffAt ℝ ∞ (fun w : ℝ × Space => C w.1 w.2) w)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), rankForm (fun y => A s y + s ^ j • C s y) x = 0) :
    Tendsto (fun s => rankForm (A s) x / s ^ j) (𝓝[>] 0) (𝓝 (-(rankLin (A 0) (C 0) x))) := by
  set Φ : ℝ × ℝ → Space → Space := fun p y => A p.1 y + p.2 • C p.1 y with hΦ
  have hπ : Tendsto (fun w : (ℝ × ℝ) × Space => (w.1.1, w.2)) (𝓝 (((0 : ℝ), (0 : ℝ)), x))
      (𝓝 ((0 : ℝ), x)) := by
    have : Continuous (fun w : (ℝ × ℝ) × Space => (w.1.1, w.2)) := by fun_prop
    simpa using this.tendsto (((0 : ℝ), (0 : ℝ)), x)
  have hsm : ∀ᶠ w in 𝓝 (((0 : ℝ), (0 : ℝ)), x), PSmoothP Φ w := by
    filter_upwards [hπ.eventually hA, hπ.eventually hC] with w h1 h2
    have e1 := h1.comp w (f := fun w : (ℝ × ℝ) × Space => (w.1.1, w.2)) (by fun_prop)
    have e2 := h2.comp w (f := fun w : (ℝ × ℝ) × Space => (w.1.1, w.2)) (by fun_prop)
    exact e1.add ((contDiffAt_fst.snd).smul e2)
  have hR := PSmoothP.rankForm hsm
  set f : ℝ × ℝ → ℝ := fun p => rankForm (Φ p) x with hf
  have hfc : ContDiffAt ℝ 1 f 0 := by
    have := hR.comp ((0 : ℝ × ℝ)) (f := fun p : ℝ × ℝ => (p, x)) (by fun_prop)
    exact this.of_le (by norm_cast)
  have key := tendsto_div_pow_of_vanish hfc hj h0
  have hlin : fderiv ℝ f 0 ((0 : ℝ), (1 : ℝ)) = rankLin (A 0) (C 0) x := by
    have hd : HasDerivAt (fun τ : ℝ => f (0, τ)) (fderiv ℝ f 0 ((0 : ℝ), (1 : ℝ))) 0 :=
      (hfc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0))
    rw [rankLin, ← hd.deriv]
  rw [hlin] at key
  refine key.congr fun s => ?_
  simp only [hf, hΦ, zero_smul, add_zero]

/-- `(τ₁, τ₂) ↦ R(B + τ₁ C₁ + τ₂ C₂)(x)` is smooth for fields smooth near `x`. -/
theorem contDiffAt_rankForm_two {B C₁ C₂ : Space → Space} {x : Space}
    (hB : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ B y) (h₁ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ C₁ y)
    (h₂ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ C₂ y) :
    ContDiffAt ℝ ∞ (fun t : ℝ × ℝ => rankForm (fun y => B y + t.1 • C₁ y + t.2 • C₂ y) x) 0 := by
  set Φ : ℝ × ℝ → Space → Space := fun t y => B y + t.1 • C₁ y + t.2 • C₂ y
  have hπ : Tendsto (fun w : (ℝ × ℝ) × Space => w.2) (𝓝 ((0 : ℝ × ℝ), x)) (𝓝 x) :=
    continuous_snd.tendsto _
  have hsm : ∀ᶠ w in 𝓝 ((0 : ℝ × ℝ), x), PSmoothP Φ w := by
    filter_upwards [hπ.eventually hB, hπ.eventually h₁, hπ.eventually h₂] with w e0 e1 e2
    exact ((e0.comp w contDiffAt_snd).add ((contDiffAt_fst.fst).smul (e1.comp w contDiffAt_snd)))
      |>.add ((contDiffAt_fst.snd).smul (e2.comp w contDiffAt_snd))
  exact (PSmoothP.rankForm hsm).comp (0 : ℝ × ℝ) (f := fun t : ℝ × ℝ => (t, x)) (by fun_prop)

/-- **Linearity of `dR_B`** in the direction. -/
theorem rankLin_add {B C₁ C₂ : Space → Space} {x : Space}
    (hB : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ B y) (h₁ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ C₁ y)
    (h₂ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ C₂ y) :
    rankLin B (fun y => C₁ y + C₂ y) x = rankLin B C₁ x + rankLin B C₂ x := by
  set f : ℝ × ℝ → ℝ := fun t => rankForm (fun y => B y + t.1 • C₁ y + t.2 • C₂ y) x with hfdef
  have hf : DifferentiableAt ℝ f 0 := (contDiffAt_rankForm_two hB h₁ h₂).differentiableAt (by simp)
  have key : ∀ v : ℝ × ℝ, deriv (fun τ : ℝ => f (τ • v)) 0 = fderiv ℝ f 0 v := fun v => by
    have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v)
      (by simp)
    simp only [Function.comp_def, one_smul, id] at h
    exact h.deriv
  have e1 : rankLin B (fun y => C₁ y + C₂ y) x =
      deriv (fun τ : ℝ => f (τ • ((1 : ℝ), (1 : ℝ)))) 0 := by
    simp only [rankLin, hfdef]
    congr 1; funext τ; congr 1; funext y
    simp [smul_add, add_assoc]
  have e2 : rankLin B C₁ x = deriv (fun τ : ℝ => f (τ • ((1 : ℝ), (0 : ℝ)))) 0 := by
    simp only [rankLin, hfdef]
    congr 1; funext τ; congr 1; funext y
    simp
  have e3 : rankLin B C₂ x = deriv (fun τ : ℝ => f (τ • ((0 : ℝ), (1 : ℝ)))) 0 := by
    simp only [rankLin, hfdef]
    congr 1; funext τ; congr 1; funext y
    simp
  rw [e1, e2, e3, key, key, key, ← map_add]
  norm_num

end Extraction

/-! ## Taylor expansion with a smooth remainder -/

section Taylor

open Set Metric
open scoped NNReal ENNReal

/-- **Taylor expansion with parameters.** For `u` with power series `p` at `0`,
`u(s y) = Σ_{k<N} s^k p_k(y) + s^N g(s, y)` with `g` jointly smooth for `|s| < 1`, `‖y‖ < a`, and
`g(0, y) = p_N(y)`. -/
theorem exists_taylor_param {u : Space → Space} {p : FormalMultilinearSeries ℝ Space Space}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r) (N : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∃ g : ℝ × Space → Space,
      (∀ z : ℝ × Space, |z.1| < 1 → ‖z.2‖ < a → ContDiffAt ℝ ∞ g z) ∧
      (∀ z : ℝ × Space, |z.1| < 1 → ‖z.2‖ < a →
        u (z.1 • z.2) = (∑ k ∈ Finset.range N, z.1 ^ k • p k (fun _ => z.2)) + z.1 ^ N • g z) ∧
      ∀ y : Space, ‖y‖ < a → g (0, y) = p N (fun _ => y) := by
  obtain ⟨s₀, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  set a : ℝ := (s₀ : ℝ) with ha
  have ha0 : 0 < a := by exact_mod_cast hs0
  have hball : ∀ z : Space, ‖z‖ < a → z ∈ Metric.eball (0 : Space) r := fun z hz => by
    rw [mem_eball_zero_iff]
    refine lt_trans ?_ hsr
    rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm]
    exact hz
  have hu : ∀ z : Space, ‖z‖ < a → ContDiffAt ℝ ∞ u z := fun z hz =>
    (hp.analyticAt_of_mem (hball z hz)).contDiffAt
  set S : Set (ℝ × Space) := {z | |z.1| < 1 ∧ ‖z.2‖ < a} with hSdef
  have hSo : IsOpen S :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hst : ParamStar S := by
    intro z hz t ht
    refine ⟨?_, hz.2⟩
    rw [abs_mul, abs_of_nonneg ht.1]
    calc t * |z.1| ≤ 1 * |z.1| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ < 1 := by simpa using hz.1
  have hsmul_lt : ∀ z ∈ S, ‖z.1 • z.2‖ < a := fun z hz => by
    rw [norm_smul, Real.norm_eq_abs]
    calc |z.1| * ‖z.2‖ ≤ 1 * ‖z.2‖ :=
          mul_le_mul_of_nonneg_right hz.1.le (norm_nonneg _)
      _ < a := by simpa using hz.2
  have hmap : ∀ (k : ℕ) (s : ℝ) (y : Space), p k (fun _ => s • y) = s ^ k • p k (fun _ => y) := by
    intro k s y
    rw [(p k).map_smul_univ (fun _ => s) (fun _ => y), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hpartial : ∀ (M : ℕ) (s : ℝ) (y : Space),
      p.partialSum M (s • y) = ∑ k ∈ Finset.range M, s ^ k • p k (fun _ => y) := fun M s y => by
    simp only [FormalMultilinearSeries.partialSum, hmap]
  set U : ℝ × Space → Space := fun z =>
    u (z.1 • z.2) - ∑ k ∈ Finset.range N, z.1 ^ k • p k (fun _ => z.2) with hUdef
  have hdiag : ∀ k, ContDiff ℝ ∞ (fun y : Space => p k (fun _ => y)) := fun k =>
    (p k).contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)
  have hU : ∀ z ∈ S, ContDiffAt ℝ ∞ U z := fun z hz => by
    refine ((hu _ (hsmul_lt z hz)).comp z (by fun_prop)).sub ?_
    refine ContDiffAt.sum fun k _ => ?_
    exact (contDiffAt_fst.pow k).smul ((hdiag k).contDiffAt.comp z contDiffAt_snd)
  have hsmul_tendsto : ∀ y : Space, Tendsto (fun s : ℝ => s • y) (𝓝 0) (𝓝 0) := fun y => by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const y
  have hSnhds : ∀ y : Space, ((0 : ℝ), y) ∈ S →
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), ((s, y) : ℝ × Space) ∈ S := fun y hy => by
    have h1 : ContinuousAt (fun s : ℝ => ((s, y) : ℝ × Space)) 0 := by fun_prop
    exact (show ∀ᶠ s in 𝓝 (0 : ℝ), ((s, y) : ℝ × Space) ∈ S from
      h1.preimage_mem_nhds (hSo.mem_nhds hy)).filter_mono nhdsWithin_le_nhds
  obtain ⟨C₁, hC₁⟩ := (hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N).bound
  have hbound : ∀ y, ((0 : ℝ), y) ∈ S →
      ∃ C, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖U (s, y)‖ ≤ C * |s| ^ N := by
    intro y _
    refine ⟨C₁ * ‖y‖ ^ N, ?_⟩
    filter_upwards [((hsmul_tendsto y).eventually hC₁).filter_mono nhdsWithin_le_nhds] with s hs
    rw [zero_add, hpartial, norm_pow, norm_norm, norm_smul, Real.norm_eq_abs, mul_pow] at hs
    simp only [hUdef]
    linarith
  obtain ⟨g, hg, hUg⟩ := hadamard_pow hSo hst hU N hbound
  refine ⟨a, ha0, g, fun z h1 h2 => hg z ⟨h1, h2⟩, fun z h1 h2 => ?_, ?_⟩
  · have := hUg z ⟨h1, h2⟩
    simp only [hUdef] at this
    rw [← this]; abel
  intro y hy
  have hy0 : ((0 : ℝ), y) ∈ S := ⟨by simp, hy⟩
  obtain ⟨C₂, hC₂⟩ := (hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (N + 1)).bound
  have hcont : ContinuousAt (fun s : ℝ => g (s, y)) 0 :=
    (hg _ hy0).continuousAt.comp (f := fun s : ℝ => ((s, y) : ℝ × Space)) (by fun_prop)
  have hlim : Tendsto (fun s : ℝ => g (s, y)) (𝓝[≠] 0) (𝓝 (p N fun _ => y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun s : ℝ => C₂ * ‖y‖ ^ (N + 1) * |s|) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => C₂ * ‖y‖ ^ (N + 1) * |s|) (𝓝 0)
          (𝓝 (C₂ * ‖y‖ ^ (N + 1) * |(0 : ℝ)|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      rw [abs_zero, mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hSnhds y hy0, self_mem_nhdsWithin,
      ((hsmul_tendsto y).eventually hC₂).filter_mono nhdsWithin_le_nhds] with s hsS hs0 hb
    have e1 : U (s, y) = s ^ N • g (s, y) := hUg (s, y) hsS
    simp only [hUdef] at e1
    rw [zero_add, hpartial, Finset.sum_range_succ, ← sub_sub, e1, ← smul_sub, norm_smul,
      norm_pow, norm_pow, norm_norm, norm_smul, Real.norm_eq_abs, mul_pow] at hb
    have hpos : 0 < |s| ^ N := pow_pos (abs_pos.mpr hs0) N
    rw [norm_norm]
    refine le_of_mul_le_mul_left ?_ hpos
    calc |s| ^ N * ‖g (s, y) - p N fun _ => y‖ ≤ C₂ * (|s| ^ (N + 1) * ‖y‖ ^ (N + 1)) := hb
      _ = |s| ^ N * (C₂ * ‖y‖ ^ (N + 1) * |s|) := by ring
  exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim

end Taylor

/-! ## The first non-invariant order of the multipole series -/

section Order

open Set Metric
open scoped NNReal ENNReal

/-- The multipole field `‖z‖⁻¹ p_k(z/‖z‖², …)`. -/
def mpole (p : FormalMultilinearSeries ℝ Space Space) (k : ℕ) (z : Space) : Space :=
  ‖z‖⁻¹ • p k (fun _ => Potential.inv z)

theorem mpole_contDiffAt (p : FormalMultilinearSeries ℝ Space Space) (k : ℕ) {z : Space}
    (hz : z ≠ 0) : ContDiffAt ℝ ∞ (mpole p k) z := by
  have h1 : ContDiffAt ℝ ∞ (fun x : Space => ‖x‖⁻¹) z :=
    (contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)
  have h2 : ContDiffAt ℝ ∞ (fun x : Space => p k (fun _ => Potential.inv x)) z :=
    ((p k).contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)).contDiffAt.comp z
      (inv_contDiffAt_top hz)
  exact h1.smul h2

/-- **The rank identity at order `j`** (note §13). For `B x = ‖x‖⁻¹ u(x/‖x‖²)` with `R(B) = 0`
near infinity and multipole fields `M_k`, `M_k = 0` for `k < l`:
`R(Σ_{i<j} s^i M_{l+i})(x) / s^j → −dR_{M_l}[M_{l+j}](x)` as `s → 0⁺`. -/
theorem tendsto_order {u : Space → Space} {p : FormalMultilinearSeries ℝ Space Space}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r) {l : ℕ}
    (hl : ∀ k < l, ∀ y, p k (fun _ => y) = 0) {j : ℕ} (hj : 1 ≤ j) {ρ₀ : ℝ}
    (hR : ∀ x : Space, ρ₀ < ‖x‖ → rankForm (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : Space, ρ < ‖x‖ →
      Tendsto (fun s => rankForm (fun z => ∑ i ∈ Finset.range j, s ^ i • mpole p (l + i) z) x /
        s ^ j) (𝓝[>] 0) (𝓝 (-(rankLin (mpole p l) (mpole p (l + j)) x))) := by
  obtain ⟨a, ha0, g, hg, hexp, hg0⟩ := exists_taylor_param hp (l + j)
  refine ⟨a⁻¹, inv_pos.mpr ha0, fun x hx => ?_⟩
  have hne : ∀ z : Space, a⁻¹ < ‖z‖ → z ≠ 0 := fun z hz h => by
    rw [h, norm_zero] at hz
    exact absurd hz (not_lt.mpr (inv_pos.mpr ha0).le)
  have hinv : ∀ z : Space, a⁻¹ < ‖z‖ → ‖Potential.inv z‖ < a := fun z hz => by
    rw [Potential.norm_inv]; exact inv_lt_of_inv_lt₀ ha0 hz
  have hx0 := hne x hx
  have hn₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set A : ℝ → Space → Space := fun s z => ∑ i ∈ Finset.range j, s ^ i • mpole p (l + i) z
  set C : ℝ → Space → Space := fun s z => ‖z‖⁻¹ • g (s, Potential.inv z)
  have hopen : IsOpen {w : ℝ × Space | |w.1| < 1 ∧ a⁻¹ < ‖w.2‖} :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
  have hmem : ((0 : ℝ), x) ∈ {w : ℝ × Space | |w.1| < 1 ∧ a⁻¹ < ‖w.2‖} := ⟨by simp, hx⟩
  have hA : ∀ᶠ w in 𝓝 ((0 : ℝ), x), ContDiffAt ℝ ∞ (fun w : ℝ × Space => A w.1 w.2) w := by
    filter_upwards [hopen.mem_nhds hmem] with w hw
    refine ContDiffAt.sum fun i _ => ?_
    exact (contDiffAt_fst.pow i).smul ((mpole_contDiffAt p _ (hne _ hw.2)).comp w contDiffAt_snd)
  have hC : ∀ᶠ w in 𝓝 ((0 : ℝ), x), ContDiffAt ℝ ∞ (fun w : ℝ × Space => C w.1 w.2) w := by
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hw0 := hne _ hw.2
    have h1 : ContDiffAt ℝ ∞ (fun x : Space => ‖x‖⁻¹) w.2 :=
      (contDiffAt_norm ℝ hw0).inv (norm_ne_zero_iff.mpr hw0)
    have h2 : ContDiffAt ℝ ∞ (fun w : ℝ × Space => ((w.1, Potential.inv w.2) : ℝ × Space)) w :=
      contDiffAt_fst.prodMk ((inv_contDiffAt_top hw0).comp w contDiffAt_snd)
    exact (h1.comp w contDiffAt_snd).smul
      ((hg (w.1, Potential.inv w.2) hw.1 (hinv _ hw.2)).comp w h2)
  -- the expansion on the germ
  have hsplit : ∀ (s : ℝ) (z : Space), |s| < 1 → a⁻¹ < ‖z‖ →
      ‖z‖⁻¹ • u (s • Potential.inv z) = s ^ l • (A s z + s ^ j • C s z) := by
    intro s z hs hz
    rw [hexp (s, Potential.inv z) hs (hinv z hz)]
    simp only [A, C, mpole]
    rw [Finset.sum_range_add, Finset.sum_eq_zero (fun k hk => by
      rw [hl k (Finset.mem_range.mp hk), smul_zero]), zero_add]
    simp only [smul_add, Finset.smul_sum, smul_smul, pow_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ring
    · congr 1; ring
  have hnhds : ∀ᶠ z in 𝓝 x, a⁻¹ < ‖z‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  have h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), rankForm (fun y => A s y + s ^ j • C s y) x = 0 := by
    have hδ : 0 < min 1 (‖x‖ / (|ρ₀| + 1)) :=
      lt_min one_pos (div_pos hn₀ (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    have hsne : s ≠ 0 := hs0.ne'
    have hs1' : |s| < 1 := by rw [abs_of_pos hs0]; exact hs1.trans_le (min_le_left _ _)
    have hgerm : (fun y => A s y + s ^ j • C s y) =ᶠ[𝓝 x] fun z =>
        (s ^ (l + 1))⁻¹ • (‖s⁻¹ • z‖⁻¹ • u (Potential.inv (s⁻¹ • z))) := by
      filter_upwards [hnhds] with z hz
      have hz0 := hne _ hz
      rw [inv_smul_apply (inv_ne_zero hsne), inv_inv, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hs0, mul_inv, inv_inv, ← smul_smul, hsplit s z hs1' hz,
        smul_smul (s ^ (l + 1))⁻¹ s, smul_smul ((s ^ (l + 1))⁻¹ * s) (s ^ l)]
      rw [show (s ^ (l + 1))⁻¹ * s * s ^ l = 1 by
        rw [pow_succ, mul_assoc, mul_comm s]; exact inv_mul_cancel₀ (by positivity), one_smul]
    have hsc := rankForm_smul_comp_smul (B := fun y => ‖y‖⁻¹ • u (Potential.inv y))
      (inv_ne_zero (pow_ne_zero (l + 1) hsne)) (inv_ne_zero hsne) x
    rw [rankForm_congr hgerm, hsc, hR _ ?_, mul_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0, inv_mul_eq_div,
      lt_div_iff₀ hs0]
    have h1 : s * (|ρ₀| + 1) < ‖x‖ := by
      have := hs1.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    nlinarith [le_abs_self ρ₀]
  have key := tendsto_rankForm_div hj hA hC h0
  have hlin : rankLin (A 0) (C 0) x = rankLin (mpole p l) (mpole p (l + j)) x := by
    simp only [rankLin]
    congr 1
    funext τ
    apply rankForm_congr
    filter_upwards [hnhds] with z hz
    simp only [A, C]
    rw [hg0 _ (hinv z hz), Finset.sum_eq_single 0 (fun i _ hi => by
      rw [zero_pow hi, zero_smul]) (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      pow_zero, one_smul, add_zero]
    rfl
  rw [hlin] at key
  exact key

theorem rankLin_conj {ρ : Space ≃ₗᵢ[ℝ] Space} (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b))
    {B C : Space → Space} (hB : ∀ y, B (ρ y) = ρ (B y)) (x : Space) :
    rankLin B (conjField ρ C) x = rankLin B C (ρ x) := by
  simp only [rankLin]
  congr 1
  funext τ
  rw [← rankForm_conj hρ]
  congr 1
  funext y
  simp only [conjField, map_add, map_smul, hB, LinearIsometryEquiv.symm_apply_apply]

/-- **The linearized identity at the first non-invariant order** (note §13). If the multipoles
`M_l, …, M_{l+j−1}` are equivariant under a rotation `ρ`, then far out
`dR_{M_l}[ρ⁻¹ M_{l+j} ρ] = dR_{M_l}[M_{l+j}]`. -/
theorem rankLin_conj_eq {u : Space → Space} {p : FormalMultilinearSeries ℝ Space Space}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r) {l : ℕ}
    (hl : ∀ k < l, ∀ y, p k (fun _ => y) = 0) {j : ℕ} (hj : 1 ≤ j) {ρ₀ : ℝ}
    (hR : ∀ x : Space, ρ₀ < ‖x‖ → rankForm (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x = 0)
    {ρ : Space ≃ₗᵢ[ℝ] Space} (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b))
    (heq : ∀ i < j, ∀ y, mpole p (l + i) (ρ y) = ρ (mpole p (l + i) y)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Space, R < ‖x‖ →
      rankLin (mpole p l) (conjField ρ (mpole p (l + j))) x =
        rankLin (mpole p l) (mpole p (l + j)) x := by
  obtain ⟨R, hR0, hlim⟩ := tendsto_order hp hl hj hR
  refine ⟨R, hR0, fun x hx => ?_⟩
  have hx' : R < ‖ρ x‖ := by rwa [LinearIsometryEquiv.norm_map]
  have hA : ∀ s : ℝ, conjField ρ (fun z => ∑ i ∈ Finset.range j, s ^ i • mpole p (l + i) z) =
      fun z => ∑ i ∈ Finset.range j, s ^ i • mpole p (l + i) z := fun s => by
    funext z
    simp only [conjField, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [heq i (Finset.mem_range.mp hi), LinearIsometryEquiv.symm_apply_apply]
  have h1 := hlim (ρ x) hx'
  have h2 := hlim x hx
  have e : (fun s => rankForm (fun z => ∑ i ∈ Finset.range j, s ^ i • mpole p (l + i) z) (ρ x) /
      s ^ j) = fun s => rankForm (fun z => ∑ i ∈ Finset.range j, s ^ i • mpole p (l + i) z) x /
      s ^ j := by
    funext s
    rw [← rankForm_conj hρ, hA]
  rw [e] at h1
  have := tendsto_nhds_unique h1 h2
  rw [rankLin_conj hρ (fun y => by simpa using heq 0 (by omega) y)]
  linarith

end Order

end PlasmaLean.Fields.QSRank
