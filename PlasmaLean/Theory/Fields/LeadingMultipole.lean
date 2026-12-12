/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorExpansion
public import PlasmaLean.Theory.Fields.QSContinuation
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The leading multipole of a field with vanishing rank form

Part of Q-40 (N-219), the rescaling step of the period-rigidity note §10: if a field
`B x = ‖x‖⁻¹ u (x / ‖x‖²)` (`u` analytic at `0`, Taylor terms `p k` vanishing below degree `l`)
has `R(B) = 0` near infinity, then its leading multipole `B_l x = ‖x‖⁻¹ p_l (x / ‖x‖²)` has
`R(B_l) = 0` near infinity.

* `rankForm_congr`: `R(B)(x)` depends only on the germ of `B` at `x`.
* `rankForm_smul_comp_smul`: `R(c B(λ ·))(x) = c⁹ λ⁶ R(B)(λ x)` (`c, λ ≠ 0`).
* `PSmooth`, `PSmooth.rankForm`: for a smooth family `B_s`, `(s, x) ↦ R(B_s)(x)` is smooth.
* `hadamard_step`, `hadamard_pow` (**Hadamard's lemma with parameters**): a smooth `f(s, y)`
  with `f(s, y) = O(|s|^l)` is `s^l g(s, y)` with `g` smooth (Mathlib's
  `ContDiffOn.parametric_intervalIntegral`).
* `rankForm_leading_eq_zero`: **the leading multipole inherits `R = 0`**. Rescale:
  `B_s(x) = s^{-(l+1)} B(x/s) = ‖x‖⁻¹ ũ(s, x/‖x‖²)` with `ũ(s, y) = s^{-l} u(s y)` smooth up to
  `s = 0` and `ũ(0, ·) = p_l`; `R(B_s) = s^{-9(l+1)-6} R(B)(x/s) = 0` for `s > 0`, and `s → 0`.
-/

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.QSRank

/-! ## Germs and scaling -/

theorem along_congr {V₁ V₂ : Space → Space} {f₁ f₂ : Space → ℝ} {x : Space}
    (hV : V₁ =ᶠ[𝓝 x] V₂) (hf : f₁ =ᶠ[𝓝 x] f₂) : along V₁ f₁ =ᶠ[𝓝 x] along V₂ f₂ := by
  filter_upwards [hV, hf.eventuallyEq_nhds] with y hy hfy
  simp only [along, hy, hfy.fderiv_eq]

theorem qB_congr {B₁ B₂ : Space → Space} {x : Space} (hB : B₁ =ᶠ[𝓝 x] B₂) :
    qB B₁ =ᶠ[𝓝 x] qB B₂ := by
  filter_upwards [hB] with y hy
  simp [qB, hy]

/-- The rank form depends only on the germ of the field. -/
theorem rankForm_congr {B₁ B₂ : Space → Space} {x : Space} (hB : B₁ =ᶠ[𝓝 x] B₂) :
    rankForm B₁ x = rankForm B₂ x := by
  have hq := qB_congr hB
  have hp : pB B₁ =ᶠ[𝓝 x] pB B₂ := along_congr hB hq
  have hw : wB B₁ =ᶠ[𝓝 x] wB B₂ := along_congr hB hp
  simp only [rankForm, gradient, hq.fderiv_eq, hp.fderiv_eq, hw.fderiv_eq]

theorem fderiv_mul_comp_smul {f : Space → ℝ} {d c : ℝ} (hd : d ≠ 0) (y : Space) :
    fderiv ℝ (fun z => d * f (c • z)) y = (d * c) • fderiv ℝ f (c • y) := by
  have := invertibleOfNonzero hd
  have h : (fun z => d * f (c • z)) = d • (fun z => f (c • z)) := rfl
  rw [h, fderiv_const_smul_of_invertible, fderiv_comp_smul, smul_smul]

theorem along_smul_comp {V : Space → Space} {f : Space → ℝ} {c d e : ℝ} (hd : d ≠ 0)
    (y : Space) :
    along (fun z => c • V (e • z)) (fun z => d * f (e • z)) y =
      c * d * e * along V f (e • y) := by
  simp only [along, fderiv_mul_comp_smul hd, map_smul, smul_eq_mul]
  rw [smul_apply, smul_eq_mul]
  ring

theorem gradient_mul_comp {f : Space → ℝ} {d c : ℝ} (hd : d ≠ 0) (y : Space) :
    gradient (fun z => d * f (c • z)) y = (d * c) • gradient f (c • y) := by
  simp only [gradient, fderiv_mul_comp_smul hd, map_smul]

theorem tripleDet_smul_smul_smul (a b c : ℝ) (u v w : Space) :
    tripleDet (a • u) (b • v) (c • w) = a * b * c * tripleDet u v w := by
  simp only [tripleDet, cross_smul_l, cross_smul_r, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  ring

/-- **Scaling of the rank form.** `R(c B(λ ·))(x) = c⁹ λ⁶ R(B)(λ x)`. -/
theorem rankForm_smul_comp_smul {B : Space → Space} {c e : ℝ} (hc : c ≠ 0) (he : e ≠ 0)
    (x : Space) :
    rankForm (fun z => c • B (e • z)) x = c ^ 9 * e ^ 6 * rankForm B (e • x) := by
  have hq : qB (fun z => c • B (e • z)) = fun z => c ^ 2 * qB B (e • z) := by
    funext z
    simp only [qB, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hp : pB (fun z => c • B (e • z)) = fun z => (c ^ 3 * e) * pB B (e • z) := by
    funext z
    rw [pB, hq, along_smul_comp (pow_ne_zero 2 hc), pB]
    ring
  have hw : wB (fun z => c • B (e • z)) = fun z => (c ^ 4 * e ^ 2) * wB B (e • z) := by
    funext z
    rw [wB, hp, along_smul_comp (mul_ne_zero (pow_ne_zero 3 hc) he), wB]
    ring
  rw [rankForm, hq, hp, hw, gradient_mul_comp (pow_ne_zero 2 hc),
    gradient_mul_comp (mul_ne_zero (pow_ne_zero 3 hc) he),
    gradient_mul_comp (mul_ne_zero (pow_ne_zero 4 hc) (pow_ne_zero 2 he)),
    tripleDet_smul_smul_smul, rankForm]
  ring

/-! ## Smooth families -/

/-- A family `Φ s x` jointly smooth at every point of `O`. -/
def PSmooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (Φ : ℝ → Space → X)
    (O : Set (ℝ × Space)) : Prop :=
  ∀ z ∈ O, ContDiffAt ℝ ∞ (fun w : ℝ × Space => Φ w.1 w.2) z

section PSmooth

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {O : Set (ℝ × Space)}

theorem PSmooth.congr {Φ Ψ : ℝ → Space → X} (h : PSmooth Φ O) (e : ∀ s x, Φ s x = Ψ s x) :
    PSmooth Ψ O := by
  have : Φ = Ψ := funext fun s => funext fun x => e s x
  exact this ▸ h

theorem PSmooth.fderiv {Φ : ℝ → Space → X} (h : PSmooth Φ O) :
    PSmooth (fun s x => fderiv ℝ (Φ s) x) O := by
  intro z hz
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (w : ℝ × Space) (y : Space) => Φ w.1 y)
      (z, z.2) := by
    have e : (Function.uncurry fun (w : ℝ × Space) (y : Space) => Φ w.1 y) =
        (fun w : ℝ × Space => Φ w.1 w.2) ∘ (fun q : (ℝ × Space) × Space => (q.1.1, q.2)) := rfl
    rw [e]
    exact ContDiffAt.comp (z, z.2) (h z hz) (by fun_prop)
  exact ContDiffAt.fderiv (f := fun (w : ℝ × Space) (y : Space) => Φ w.1 y) (g := fun w => w.2)
    h1 contDiffAt_snd (by simp)

theorem PSmooth.clm (L : X →L[ℝ] Y) {Φ : ℝ → Space → X} (h : PSmooth Φ O) :
    PSmooth (fun s x => L (Φ s x)) O := fun z hz =>
  L.contDiff.contDiffAt.comp z (h z hz)

theorem PSmooth.bilinear (L : X →L[ℝ] Y →L[ℝ] Z) {Φ : ℝ → Space → X} {Ψ : ℝ → Space → Y}
    (h₁ : PSmooth Φ O) (h₂ : PSmooth Ψ O) : PSmooth (fun s x => L (Φ s x) (Ψ s x)) O :=
  fun z hz => (L.contDiff.contDiffAt.comp z (h₁ z hz)).clm_apply (h₂ z hz)

theorem PSmooth.along {V : ℝ → Space → Space} {f : ℝ → Space → ℝ} (hV : PSmooth V O)
    (hf : PSmooth f O) : PSmooth (fun s x => along (V s) (f s) x) O :=
  (hV.bilinear (ContinuousLinearMap.apply ℝ ℝ) hf.fderiv).congr fun _ _ => rfl

theorem PSmooth.gradient {f : ℝ → Space → ℝ} (hf : PSmooth f O) :
    PSmooth (fun s x => gradient (f s) x) O :=
  (hf.fderiv.clm (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap).congr
    fun _ _ => rfl

theorem PSmooth.qB {B : ℝ → Space → Space} (hB : PSmooth B O) :
    PSmooth (fun s x => qB (B s) x) O :=
  (hB.bilinear (innerSL ℝ (E := Space)) hB).congr fun s x => by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]; rfl

/-- The rank form of a smooth family is jointly smooth. -/
theorem PSmooth.rankForm {B : ℝ → Space → Space} (hB : PSmooth B O) :
    PSmooth (fun s x => rankForm (B s) x) O := by
  have hq := hB.qB
  have hp : PSmooth (fun s x => pB (B s) x) O := hB.along hq
  have hw : PSmooth (fun s x => wB (B s) x) O := hB.along hp
  exact ((hq.gradient).bilinear (innerSL ℝ (E := Space))
    ((hp.gradient).bilinear crossBilinear hw.gradient)).congr fun _ _ => rfl

theorem PSmooth.continuousAt_param {Φ : ℝ → Space → X} (h : PSmooth Φ O) {s₀ : ℝ} {x : Space}
    (hx : (s₀, x) ∈ O) : ContinuousAt (fun s => Φ s x) s₀ :=
  (h _ hx).continuousAt.comp (f := fun s => (s, x)) (by fun_prop)

end PSmooth

/-! ## Hadamard's lemma with parameters -/

section Hadamard

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- `S` is star-shaped in the parameter: `(s, y) ∈ S`, `t ∈ [0, 1]` ⇒ `(t s, y) ∈ S`. -/
def ParamStar (S : Set (ℝ × Space)) : Prop :=
  ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, (t * z.1, z.2) ∈ S

/-- The parameter derivative `∂_s f`. -/
def dParam (f : ℝ × Space → X) (z : ℝ × Space) : X := fderiv ℝ f z ((1 : ℝ), (0 : Space))

/-- **Hadamard's lemma, one step.** `f(s, y) = f(0, y) + s g(s, y)` with
`g(s, y) = ∫₀¹ ∂_s f(t s, y) dt` smooth. -/
theorem hadamard_step {f : ℝ × Space → X} {S : Set (ℝ × Space)} (hS : IsOpen S)
    (hst : ParamStar S) (hf : ∀ z ∈ S, ContDiffAt ℝ ∞ f z) :
    (∀ z ∈ S, ContDiffAt ℝ ∞
      (fun z : ℝ × Space => ∫ t in (0 : ℝ)..1, dParam f (t * z.1, z.2)) z) ∧
    ∀ z ∈ S, f z = f (0, z.2) + z.1 • ∫ t in (0 : ℝ)..1, dParam f (t * z.1, z.2) := by
  have hD : ∀ w ∈ S, ContDiffAt ℝ ∞ (dParam f) w := fun w hw =>
    ((hf w hw).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hIcc : ∀ t : ℝ, t ∈ uIcc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    simpa [uIcc_of_le zero_le_one] using ht
  constructor
  · have hon : ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry fun (z : ℝ × Space) (t : ℝ) => dParam f (t * z.1, z.2))
        (S ×ˢ uIcc (0 : ℝ) 1) := by
      intro q hq
      have hq1 : (q.2 * q.1.1, q.1.2) ∈ S := hst q.1 hq.1 q.2 (hIcc _ hq.2)
      exact (ContDiffAt.comp (g := dParam f)
        (f := fun q : (ℝ × Space) × ℝ => (q.2 * q.1.1, q.1.2)) q (hD _ hq1)
        (by fun_prop)).contDiffWithinAt
    have h := hon.parametric_intervalIntegral (μ := MeasureTheory.volume) hS
    intro z hz
    exact h.contDiffAt (hS.mem_nhds hz)
  · rintro ⟨s, y⟩ hz
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => f (t * s, y)) (s • dParam f (t * s, y)) t := by
      intro t ht
      have hmem : (t * s, y) ∈ S := hst (s, y) hz t (hIcc t ht)
      have h1 : HasFDerivAt f (fderiv ℝ f (t * s, y)) (t * s, y) :=
        ((hf _ hmem).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => ((t * s, y) : ℝ × Space)) ((1 * s, 0) : ℝ × Space) t :=
        ((hasDerivAt_id t).mul_const s).prodMk (hasDerivAt_const t y)
      have h3 := h1.comp_hasDerivAt t h2
      convert h3 using 1
      · rfl
      unfold dParam
      rw [← map_smul]
      congr 1
      simp
    have hcont : ContinuousOn (fun t : ℝ => s • dParam f (t * s, y)) (uIcc (0 : ℝ) 1) := by
      intro t ht
      have hmem : (t * s, y) ∈ S := hst (s, y) hz t (hIcc t ht)
      exact ((hD _ hmem).continuousAt.comp (f := fun t : ℝ => ((t * s, y) : ℝ × Space))
        (by fun_prop)).const_smul s |>.continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [intervalIntegral.integral_smul] at h
    simp only [one_mul, zero_mul] at h
    simp only
    rw [h]
    abel

/-- **Hadamard's lemma with parameters.** If `f` is smooth on a parameter-star-shaped open set
`S` and `f(s, y) = O(|s|^l)` as `s → 0` for each `y` with `(0, y) ∈ S`, then
`f(s, y) = s^l g(s, y)` with `g` smooth on `S`. -/
theorem hadamard_pow {f : ℝ × Space → X} {S : Set (ℝ × Space)} (hS : IsOpen S)
    (hst : ParamStar S) (hf : ∀ z ∈ S, ContDiffAt ℝ ∞ f z) (l : ℕ)
    (hbound : ∀ y, ((0 : ℝ), y) ∈ S → ∃ C, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖f (s, y)‖ ≤ C * |s| ^ l) :
    ∃ g : ℝ × Space → X, (∀ z ∈ S, ContDiffAt ℝ ∞ g z) ∧ ∀ z ∈ S, f z = z.1 ^ l • g z := by
  have key : ∀ j ≤ l, ∃ g : ℝ × Space → X, (∀ z ∈ S, ContDiffAt ℝ ∞ g z) ∧
      ∀ z ∈ S, f z = z.1 ^ j • g z := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨f, hf, fun z _ => by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨g, hg, hfg⟩ := ih (Nat.le_of_succ_le hj)
      have hg0 : ∀ y, ((0 : ℝ), y) ∈ S → g (0, y) = 0 := by
        intro y hy
        obtain ⟨C, hC⟩ := hbound y hy
        have hcont : ContinuousAt (fun s : ℝ => g (s, y)) 0 :=
          (hg _ hy).continuousAt.comp (f := fun s : ℝ => ((s, y) : ℝ × Space)) (by fun_prop)
        have hS' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ((s, y) : ℝ × Space) ∈ S := by
          have h1 : ContinuousAt (fun s : ℝ => ((s, y) : ℝ × Space)) 0 := by fun_prop
          exact (show ∀ᶠ s in 𝓝 (0 : ℝ), ((s, y) : ℝ × Space) ∈ S from
            h1.preimage_mem_nhds (hS.mem_nhds hy)).filter_mono nhdsWithin_le_nhds
        have hlim : Tendsto (fun s : ℝ => g (s, y)) (𝓝[≠] 0) (𝓝 0) := by
          have ht : Tendsto (fun s : ℝ => C * |s| ^ (l - j)) (𝓝[≠] 0) (𝓝 0) := by
            have h1 : Tendsto (fun s : ℝ => C * |s| ^ (l - j)) (𝓝 0)
                (𝓝 (C * |(0 : ℝ)| ^ (l - j))) :=
              ((continuous_const.mul (continuous_abs.pow _)).tendsto 0)
            rw [abs_zero, zero_pow (by omega), mul_zero] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          refine squeeze_zero_norm' ?_ ht
          filter_upwards [hC, hS', self_mem_nhdsWithin] with s hs hsS hs0
          rw [hfg _ hsS, norm_smul, norm_pow, Real.norm_eq_abs] at hs
          have hpos : 0 < |s| ^ j := pow_pos (abs_pos.mpr hs0) j
          have hsplit : |s| ^ l = |s| ^ j * |s| ^ (l - j) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hsplit] at hs
          exact le_of_mul_le_mul_left (by linarith) hpos
        exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim
      obtain ⟨hh, hgh⟩ := hadamard_step hS hst hg
      refine ⟨_, hh, fun z hz => ?_⟩
      have hz0 : ((0 : ℝ), z.2) ∈ S := by simpa using hst z hz 0 ⟨le_rfl, zero_le_one⟩
      rw [hfg z hz, hgh z hz, hg0 z.2 hz0, zero_add, smul_smul, pow_succ]
  exact key l le_rfl

end Hadamard

/-! ## The leading multipole -/

open PlasmaLean.Potential in
theorem inv_contDiffAt_top {y : Space} (hy : y ≠ 0) : ContDiffAt ℝ ∞ Potential.inv y := by
  have : Potential.inv = fun z : E3 => ‖z‖ ^ (-2 : ℝ) • z := funext inv_eq
  rw [this]
  exact ((contDiffAt_norm ℝ hy).rpow_const_of_ne (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id

theorem inv_eq_inv_sq (y : Space) : Potential.inv y = (‖y‖ ^ 2)⁻¹ • y := by
  rw [Potential.inv_eq, Real.rpow_neg (norm_nonneg y)]
  norm_cast

theorem inv_smul_apply {c : ℝ} (hc : c ≠ 0) (y : Space) :
    Potential.inv (c • y) = c⁻¹ • Potential.inv y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [inv_eq_inv_sq]
  rw [inv_eq_inv_sq, inv_eq_inv_sq, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  congr 1
  have : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp

/-- An operator `T` on vector fields that is local, scaling-covariant (it vanishes on
`c B(e ·)` at `x` whenever it vanishes on `B` at `e x`), and continuous along smooth families.
Examples: the rank form, and any continuous linear function of the derivative (curl, divergence). -/
structure Covariant {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : (Space → Space) → Space → X) : Prop where
  congr : ∀ {B₁ B₂ : Space → Space} {x : Space}, B₁ =ᶠ[𝓝 x] B₂ → T B₁ x = T B₂ x
  scale : ∀ (B : Space → Space) {c e : ℝ} (x : Space), c ≠ 0 → e ≠ 0 → T B (e • x) = 0 →
    T (fun z => c • B (e • z)) x = 0
  param : ∀ {Φ : ℝ → Space → Space} {O : Set (ℝ × Space)} {x : Space}, PSmooth Φ O →
    ((0 : ℝ), x) ∈ O → ContinuousAt (fun s => T (Φ s) x) 0

theorem covariant_rankForm : Covariant rankForm where
  congr h := rankForm_congr h
  scale B c e x hc he h := by rw [rankForm_smul_comp_smul hc he, h, mul_zero]
  param hΦ hx := hΦ.rankForm.continuousAt_param hx

theorem fderiv_smul_comp_smul {B : Space → Space} {c e : ℝ} (hc : c ≠ 0) (x : Space) :
    fderiv ℝ (fun z => c • B (e • z)) x = (c * e) • fderiv ℝ B (e • x) := by
  have := invertibleOfNonzero hc
  have h : (fun z => c • B (e • z)) = c • (fun z => B (e • z)) := rfl
  rw [h, fderiv_const_smul_of_invertible, fderiv_comp_smul, smul_smul]

/-- A continuous linear function of the derivative is covariant. -/
theorem covariant_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : (Space →L[ℝ] Space) →L[ℝ] X) : Covariant (fun B x => L (fderiv ℝ B x)) where
  congr h := by simp only [h.fderiv_eq]
  scale B c e x hc _ h := by
    rw [fderiv_smul_comp_smul hc, map_smul]
    change (c * e) • L (fderiv ℝ B (e • x)) = 0
    rw [h, smul_zero]
  param hΦ hx := (hΦ.fderiv.clm L).continuousAt_param hx

/-- **The leading multipole inherits every covariant identity** (note §10, rescaling). Let `u`
have the power series `p` on a ball at `0`, with `p k = 0` for `k < l`, and let
`B x = ‖x‖⁻¹ u (x / ‖x‖²)`. If a covariant `T` vanishes on `B` outside some ball, it vanishes on
the leading multipole `B_l x = ‖x‖⁻¹ p_l (x / ‖x‖²)` outside some ball. -/
theorem leading_eq_zero_of_covariant {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : (Space → Space) → Space → X} (hT : Covariant T) {u : Space → Space}
    {p : FormalMultilinearSeries ℝ Space Space} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r)
    {l : ℕ} (hl : ∀ k < l, ∀ y, p k (fun _ => y) = 0) {ρ₀ : ℝ}
    (hR : ∀ x : Space, ρ₀ < ‖x‖ → T (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : Space, ρ < ‖x‖ →
      T (fun z => ‖z‖⁻¹ • p l (fun _ => Potential.inv z)) x = 0 := by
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
  -- the domain `|s| < 1`, `‖y‖ < a` and `U (s, y) = u (s y)`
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
  set U : ℝ × Space → Space := fun z => u (z.1 • z.2) with hUdef
  have hU : ∀ z ∈ S, ContDiffAt ℝ ∞ U z := fun z hz =>
    (hu _ (hsmul_lt z hz)).comp z (by fun_prop)
  -- Taylor bounds
  have hpart : ∀ y : Space, p.partialSum l y = 0 := fun y =>
    Finset.sum_eq_zero fun k hk => hl k (Finset.mem_range.mp hk) y
  have hpart' : ∀ y : Space, p.partialSum (l + 1) y = p l (fun _ => y) := fun y => by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
    rw [show (∑ k ∈ Finset.range l, p k fun _ => y) = p.partialSum l y from rfl, hpart, zero_add]
  have hsmul_tendsto : ∀ y : Space, Tendsto (fun s : ℝ => s • y) (𝓝 0) (𝓝 0) := fun y => by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const y
  have hmap : ∀ (s : ℝ) (y : Space), p l (fun _ => s • y) = s ^ l • p l (fun _ => y) := by
    intro s y
    rw [(p l).map_smul_univ (fun _ => s) (fun _ => y), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hSnhds : ∀ y : Space, ((0 : ℝ), y) ∈ S →
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), ((s, y) : ℝ × Space) ∈ S := fun y hy => by
    have h1 : ContinuousAt (fun s : ℝ => ((s, y) : ℝ × Space)) 0 := by fun_prop
    exact (show ∀ᶠ s in 𝓝 (0 : ℝ), ((s, y) : ℝ × Space) ∈ S from
      h1.preimage_mem_nhds (hSo.mem_nhds hy)).filter_mono nhdsWithin_le_nhds
  obtain ⟨C₁, hC₁⟩ := (hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow l).bound
  have hbound : ∀ y, ((0 : ℝ), y) ∈ S →
      ∃ C, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖U (s, y)‖ ≤ C * |s| ^ l := by
    intro y _
    refine ⟨C₁ * ‖y‖ ^ l, ?_⟩
    filter_upwards [((hsmul_tendsto y).eventually hC₁).filter_mono nhdsWithin_le_nhds] with s hs
    rw [zero_add, hpart, sub_zero, norm_pow, norm_norm, norm_smul, Real.norm_eq_abs,
      mul_pow] at hs
    simp only [hUdef]
    linarith
  obtain ⟨g, hg, hUg⟩ := hadamard_pow hSo hst hU l hbound
  -- `g (0, ·)` is the leading term
  have hg0 : ∀ y : Space, ‖y‖ < a → g (0, y) = p l (fun _ => y) := by
    intro y hy
    have hy0 : ((0 : ℝ), y) ∈ S := ⟨by simp, hy⟩
    obtain ⟨C₂, hC₂⟩ := (hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (l + 1)).bound
    have hcont : ContinuousAt (fun s : ℝ => g (s, y)) 0 :=
      (hg _ hy0).continuousAt.comp (f := fun s : ℝ => ((s, y) : ℝ × Space)) (by fun_prop)
    have hlim : Tendsto (fun s : ℝ => g (s, y)) (𝓝[≠] 0) (𝓝 (p l fun _ => y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have ht : Tendsto (fun s : ℝ => C₂ * ‖y‖ ^ (l + 1) * |s|) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => C₂ * ‖y‖ ^ (l + 1) * |s|) (𝓝 0)
            (𝓝 (C₂ * ‖y‖ ^ (l + 1) * |(0 : ℝ)|)) :=
          (continuous_const.mul continuous_abs).tendsto 0
        rw [abs_zero, mul_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [hSnhds y hy0, self_mem_nhdsWithin,
        ((hsmul_tendsto y).eventually hC₂).filter_mono nhdsWithin_le_nhds] with s hsS hs0 hb
      have e1 : u (s • y) = s ^ l • g (s, y) := hUg (s, y) hsS
      rw [zero_add, hpart', e1, hmap, ← smul_sub, norm_smul, norm_pow, norm_pow, norm_norm,
        norm_smul, Real.norm_eq_abs, mul_pow] at hb
      have hpos : 0 < |s| ^ l := pow_pos (abs_pos.mpr hs0) l
      rw [norm_norm]
      refine le_of_mul_le_mul_left ?_ hpos
      calc |s| ^ l * ‖g (s, y) - p l fun _ => y‖ ≤ C₂ * (|s| ^ (l + 1) * ‖y‖ ^ (l + 1)) := hb
        _ = |s| ^ l * (C₂ * ‖y‖ ^ (l + 1) * |s|) := by ring
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim
  -- the rescaled family `Φ s x = ‖x‖⁻¹ g (s, x/‖x‖²)`
  set Φ : ℝ → Space → Space := fun s x => ‖x‖⁻¹ • g (s, Potential.inv x) with hΦdef
  set O : Set (ℝ × Space) := {w | |w.1| < 1 ∧ a⁻¹ < ‖w.2‖} with hOdef
  have hinvS : ∀ (s : ℝ) (x : Space), |s| < 1 → a⁻¹ < ‖x‖ →
      ((s, Potential.inv x) : ℝ × Space) ∈ S :=
    fun s x hs hx => ⟨hs, by rw [Potential.norm_inv]; exact inv_lt_of_inv_lt₀ ha0 hx⟩
  have hne : ∀ x : Space, a⁻¹ < ‖x‖ → x ≠ 0 := fun x hx h => by
    rw [h, norm_zero] at hx
    exact absurd hx (not_lt.mpr (inv_pos.mpr ha0).le)
  have hΦ : PSmooth Φ O := by
    intro w hw
    have hx0 := hne _ hw.2
    have h1 : ContDiffAt ℝ ∞ (fun x : Space => ‖x‖⁻¹) w.2 :=
      (contDiffAt_norm ℝ hx0).inv (norm_ne_zero_iff.mpr hx0)
    have h2 : ContDiffAt ℝ ∞ (fun w : ℝ × Space => ((w.1, Potential.inv w.2) : ℝ × Space)) w :=
      contDiffAt_fst.prodMk ((inv_contDiffAt_top hx0).comp w contDiffAt_snd)
    exact (h1.comp w contDiffAt_snd).smul ((hg _ (hinvS _ _ hw.1 hw.2)).comp w h2)
  refine ⟨a⁻¹, inv_pos.mpr ha0, fun x₀ hx₀ => ?_⟩
  have hx₀0 := hne _ hx₀
  have hn₀ : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀0
  have hnhds : ∀ᶠ z in 𝓝 x₀, a⁻¹ < ‖z‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx₀
  -- `R(Φ s) = 0` for small `s > 0`
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), T (Φ s) x₀ = 0 := by
    have hδ : 0 < min 1 (‖x₀‖ / (|ρ₀| + 1)) :=
      lt_min one_pos (div_pos hn₀ (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    have hsne : s ≠ 0 := hs0.ne'
    have hs1' : |s| < 1 := by rw [abs_of_pos hs0]; exact hs1.trans_le (min_le_left _ _)
    have hgerm : Φ s =ᶠ[𝓝 x₀] fun z =>
        (s ^ (l + 1))⁻¹ • (‖s⁻¹ • z‖⁻¹ • u (Potential.inv (s⁻¹ • z))) := by
      filter_upwards [hnhds] with z hz
      have hz0 := hne _ hz
      have hmem := hinvS s z hs1' hz
      have e1 : u (s • Potential.inv z) = s ^ l • g (s, Potential.inv z) := hUg _ hmem
      simp only [hΦdef]
      rw [inv_smul_apply (inv_ne_zero hsne), inv_inv, e1, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hs0, smul_smul, smul_smul]
      congr 1
      have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      field_simp
      ring
    rw [hT.congr hgerm]
    refine hT.scale (fun x => ‖x‖⁻¹ • u (Potential.inv x)) x₀ (inv_ne_zero (pow_ne_zero _ hsne))
      (inv_ne_zero hsne) (hR _ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0, inv_mul_eq_div,
      lt_div_iff₀ hs0]
    have h1 : s * (|ρ₀| + 1) < ‖x₀‖ := by
      have := hs1.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    nlinarith [le_abs_self ρ₀]
  -- pass to the limit `s → 0`
  have hc : ContinuousAt (fun s => T (Φ s) x₀) 0 :=
    hT.param hΦ (show ((0 : ℝ), x₀) ∈ O from ⟨by simp, hx₀⟩)
  have h0 : T (Φ 0) x₀ = 0 :=
    tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm))
  rw [← h0]
  apply hT.congr
  filter_upwards [hnhds] with z hz
  simp only [hΦdef]
  rw [hg0 _ (by rw [Potential.norm_inv]; exact inv_lt_of_inv_lt₀ ha0 hz)]

/-- **The leading multipole inherits `R = 0`.** -/
theorem rankForm_leading_eq_zero {u : Space → Space}
    {p : FormalMultilinearSeries ℝ Space Space} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r)
    {l : ℕ} (hl : ∀ k < l, ∀ y, p k (fun _ => y) = 0) {ρ₀ : ℝ}
    (hR : ∀ x : Space, ρ₀ < ‖x‖ →
      rankForm (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : Space, ρ < ‖x‖ →
      rankForm (fun z => ‖z‖⁻¹ • p l (fun _ => Potential.inv z)) x = 0 :=
  leading_eq_zero_of_covariant covariant_rankForm hp hl hR

/-- **The leading multipole of a decaying exterior field** (note §10). Let `B` be harmonic
outside the ball of radius `R > 0`, `‖B x‖ ≤ C ‖x‖⁻²` there, `B` not eventually zero at
infinity, and `R(B) = 0` outside some ball. Then `B x = Σ_k ‖x‖⁻¹ p_k (x / ‖x‖²)` for large `‖x‖`,
with a first nonzero term `p_l`, and the leading multipole `B_l x = ‖x‖⁻¹ p_l (x / ‖x‖²)` has
`R(B_l) = 0` outside some ball. -/
theorem exists_leading_multipole {B : Space → Space} {R C : ℝ} (hR : 0 < R)
    (hB : HarmonicOnNhd B {x | R < ‖x‖})
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-2 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) {ρ₀ : ℝ}
    (hrank : ∀ x : Space, ρ₀ < ‖x‖ → rankForm B x = 0) :
    ∃ (p : FormalMultilinearSeries ℝ Space Space) (l : ℕ) (ρ : ℝ), 0 < ρ ∧ 1 ≤ l ∧
      (∃ (u : Space → Space) (r : ℝ≥0∞), HasFPowerSeriesOnBall u p 0 r ∧
        ∀ x : Space, R < ‖x‖ → ‖x‖⁻¹ • u (Potential.inv x) = B x) ∧
      (∃ y, p l (fun _ => y) ≠ 0) ∧ (∀ k < l, ∀ y, p k (fun _ => y) = 0) ∧
      (∀ x : Space, ρ < ‖x‖ →
        HasSum (fun k => ‖x‖⁻¹ • p k (fun _ => Potential.inv x)) (B x)) ∧
      (∀ x : Space, ρ < ‖x‖ →
        rankForm (fun z => ‖z‖⁻¹ • p l (fun _ => Potential.inv z)) x = 0) ∧
      ∀ (L : (Space →L[ℝ] Space) →L[ℝ] ℝ) (ρ₁ : ℝ),
        (∀ x : Space, ρ₁ < ‖x‖ → L (fderiv ℝ B x) = 0) →
        ∃ ρ' : ℝ, ∀ x : Space, ρ' < ‖x‖ →
          L (fderiv ℝ (fun z => ‖z‖⁻¹ • p l (fun _ => Potential.inv z)) x) = 0 := by
  -- components and their Kelvin transforms
  set Bi : Fin 3 → Space → ℝ := fun i y => EuclideanSpace.proj i (B y) with hBi
  have hBih : ∀ i, HarmonicOnNhd (Bi i) {x | R < ‖x‖} := fun i x hx =>
    (hB x hx).comp_CLM (EuclideanSpace.proj i)
  have hBid : ∀ i, ∀ x : Space, R < ‖x‖ → |Bi i x| ≤ C * ‖x‖ ^ (-2 : ℝ) := fun i x hx => by
    have h1 : |Bi i x| ≤ ‖B x‖ := by
      simpa [hBi, Real.norm_eq_abs] using PiLp.norm_apply_le (B x) i
    exact h1.trans (hdec x hx)
  set ui : Fin 3 → Space → ℝ := fun i => Function.update (Potential.kelvin (Bi i)) 0 0 with hui
  have huih : ∀ i, HarmonicOnNhd (ui i) (ball 0 R⁻¹) := fun i =>
    Potential.harmonicOnNhd_update_kelvin hR (hBih i) (hBid i)
  set u : Space → Space := fun y => (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => ui i y)
    with hu
  have hua : AnalyticAt ℝ u 0 := by
    have h1 : AnalyticAt ℝ (fun y => fun i => ui i y) (0 : Space) :=
      AnalyticAt.pi fun i => (huih i 0 (mem_ball_self (inv_pos.mpr hR))).analyticAt
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.analyticAt _).comp h1
  obtain ⟨p, r, hp⟩ := hua
  -- `B x = ‖x‖⁻¹ u (I x)` outside the ball of radius `R`
  have hBu : ∀ x : Space, R < ‖x‖ → ‖x‖⁻¹ • u (Potential.inv x) = B x := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; linarith
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    ext i
    change ‖x‖⁻¹ * ui i (Potential.inv x) = Bi i x
    simp only [hui]
    rw [Function.update_of_ne (Potential.inv_apply_ne_zero hx0), Potential.kelvin,
      Potential.inv_inv_eq, Potential.norm_inv, Real.inv_rpow hn.le, Real.rpow_neg_one,
      inv_inv, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  -- radius of convergence
  obtain ⟨s₀, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have ha0 : 0 < (s₀ : ℝ) := by exact_mod_cast hs0
  set ρ₁ : ℝ := max R (s₀ : ℝ)⁻¹ with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_max_of_lt_left hR
  have hsum : ∀ x : Space, ρ₁ < ‖x‖ →
      HasSum (fun k => ‖x‖⁻¹ • p k (fun _ => Potential.inv x)) (B x) := by
    intro x hx
    have hxR : R < ‖x‖ := (le_max_left _ _).trans_lt hx
    have hn : 0 < ‖x‖ := hR.trans hxR
    have hmem : Potential.inv x ∈ Metric.eball (0 : Space) r := by
      rw [mem_eball_zero_iff]
      refine lt_trans ?_ hsr
      rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm,
        Potential.norm_inv]
      exact (inv_lt_comm₀ hn ha0).mpr ((le_max_right _ _).trans_lt hx)
    have h := (hp.hasSum hmem).const_smul (‖x‖⁻¹)
    rw [zero_add, hBu x hxR] at h
    exact h
  -- some coefficient is nonzero
  have hex : ∃ k, ∃ y, p k (fun _ => y) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨x, hx, hBx⟩ := hne ρ₁
    have h := hsum x hx
    simp only [hall, smul_zero] at h
    exact hBx (h.unique hasSum_zero)
  classical
  set l := Nat.find hex with hl
  have hpl : ∃ y, p l (fun _ => y) ≠ 0 := Nat.find_spec hex
  have hlow : ∀ k < l, ∀ y, p k (fun _ => y) = 0 := fun k hk => by
    have := Nat.find_min hex hk
    simpa using this
  -- the rank form of `‖x‖⁻¹ u (I x)` vanishes near infinity
  have hrank' : ∀ x : Space, max ρ₀ R < ‖x‖ →
      rankForm (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x = 0 := by
    intro x hx
    rw [← hrank x ((le_max_left _ _).trans_lt hx)]
    apply rankForm_congr
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      ((le_max_right _ _).trans_lt hx)] with z hz
    exact hBu z hz
  obtain ⟨ρ₂, hρ₂, hlead⟩ := rankForm_leading_eq_zero hp hlow hrank'
  -- `p 0 = 0`, since `u 0 = 0`
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · exfalso
      obtain ⟨y, hy⟩ := hpl
      apply hy
      rw [h0, hp.coeff_zero]
      ext i
      change ui i 0 = 0
      simp [hui]
    · exact h0
  refine ⟨p, l, max ρ₁ ρ₂, lt_max_of_lt_left hρ₁0, hl1, ⟨u, r, hp, hBu⟩, hpl, hlow, fun x hx => ?_,
    fun x hx => ?_, fun L ρ₃ hL => ?_⟩
  · exact hsum x ((le_max_left _ _).trans_lt hx)
  · exact hlead x ((le_max_right _ _).trans_lt hx)
  · have hL' : ∀ x : Space, max ρ₃ R < ‖x‖ →
        L (fderiv ℝ (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x) = 0 := by
      intro x hx
      rw [← hL x ((le_max_left _ _).trans_lt hx)]
      apply (covariant_clm L).congr
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        ((le_max_right _ _).trans_lt hx)] with z hz
      exact hBu z hz
    obtain ⟨ρ', -, h⟩ := leading_eq_zero_of_covariant (covariant_clm L) hp hlow hL'
    exact ⟨ρ', h⟩

end PlasmaLean.Fields.QSRank
