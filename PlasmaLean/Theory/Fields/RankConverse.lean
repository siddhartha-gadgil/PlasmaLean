/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.RegularTorus
public import PlasmaLean.Theory.Fields.ExteriorLine

/-!
# The converse to Proposition [rankzero] (paper, after Theorem [rankrig])

If the rank form `R(B)` of an exterior vacuum field vanishes on a nonempty open set `U`, then
Theorem [rankrig] gives a rotation field `K y = a × (y − c)`, `a ≠ 0`, with `[K, B] = 0` and
`K · B = 0` on `D`. Some small ball in `U` misses the axis of `K` and either misses the zeros
of `B` or lies in them, and on it `K` is a weak generator: `B` is weakly quasisymmetric with
`ξ = K` and a local flux `ψ` (`exists_ball_weakQS_of_rank_of_poleTest`).

The local statement is `weakQS_rotation_of_lieBracket`. On a ball in `D`:
* `curl (B × K) = B div K − K div B + (K · ∇) B − (B · ∇) K = [K, B] = 0`, since `div K = 0`
  (`a ×` is skew) and `div B = 0` (`inner_curlOp_crossDeriv`). So the one-form `⟪B × K, ·⟫`
  has symmetric derivative, and the Poincaré lemma on the convex ball gives `ψ` with
  `B × K = −∇ψ`; `ψ` is `C²` since `B` is;
* `K(|B|²) = 2 ⟪B, DB K⟫ = 2 ⟪B, DK B⟫ = 2 ⟪B, a × B⟫ = 0`, so `K(|B|) = 0` where `B ≠ 0`;
  where `B` vanishes identically on the ball, `|B| = 0` there.

The paper chooses the ball by analyticity (a small ball missing the axis and the zeros of `B`).
Here no analyticity is used: if `B` vanishes identically on `U`, the ball is taken in `U`, and
`(ξ, ψ) = (K, const)` is a weak quasisymmetry since `|B| ≡ 0` there.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace Gradient

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Vacuum PlasmaLean.Fields PlasmaLean.Contract PlasmaLean.Fields.QSRank
open PlasmaLean.Forms

/-- The rotation field `K y = a × (y − c)` has derivative `a × ·`. -/
theorem hasFDerivAt_rot (a c x : Space) :
    HasFDerivAt (fun y => cross a (y - c)) (crossBilinear a) x := by
  have e : (fun y => cross a (y - c)) = fun y => crossBilinear a y - crossBilinear a c :=
    funext fun y => by rw [← map_sub]; rfl
  rw [e]
  exact (crossBilinear a).hasFDerivAt.sub_const _

theorem divOp_crossBilinear (a : Space) : divOp (crossBilinear a) = 0 := by
  simp [divOp_apply, crossBilinear_apply, cross, crossProduct]

/-- A rotation axis meets no open set: some point of a nonempty open set is off the axis. -/
theorem exists_mem_cross_ne {W : Set Space} (hW : IsOpen W) {w : Space} (hw : w ∈ W)
    {a : Space} (ha : a ≠ 0) (c : Space) : ∃ z ∈ W, cross a (z - c) ≠ 0 := by
  by_cases h0 : cross a (w - c) = 0
  · obtain ⟨e, he⟩ : ∃ e : Space, cross a e ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      apply ha
      have h0' := congrArg (fun v : Space => v 1) (hcon (EuclideanSpace.single 0 1))
      have h0'' := congrArg (fun v : Space => v 2) (hcon (EuclideanSpace.single 0 1))
      have h1' := congrArg (fun v : Space => v 2) (hcon (EuclideanSpace.single 1 1))
      simp [cross, crossProduct] at h0' h0'' h1'
      ext i
      fin_cases i
      · simpa using h1'
      · simpa using h0''
      · simpa using h0'
    have he0 : e ≠ 0 := fun h => he (by simp [h, cross])
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW w hw
    set t : ℝ := ε / (2 * ‖e‖)
    have hen : 0 < ‖e‖ := norm_pos_iff.mpr he0
    have ht : 0 < t := by positivity
    refine ⟨w + t • e, hball ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      have : t * ‖e‖ = ε / 2 := by
        rw [show t = ε / (2 * ‖e‖) from rfl]
        field_simp
      linarith
    · have : cross a (w + t • e - c) = cross a (w - c) + t • cross a e := by
        rw [show w + t • e - c = (w - c) + t • e by abel, ← crossBilinear_apply, map_add,
          map_smul]
        rfl
      rw [this, h0, zero_add]
      exact smul_ne_zero ht.ne' he
  · exact ⟨w, hw, h0⟩

/-- **The rotation is a weak generator on a ball** (paper, after Theorem [rankrig]). Let `B` be
a vacuum field on `D` with `[K, B] = 0` on `D` for `K y = a × (y − c)`. On a ball `U ⊆ D` off
the axis on which `B` either has no zeros or vanishes identically, `B` is weakly
quasisymmetric with generator `K` and a `C²` flux `ψ`. -/
theorem weakQS_rotation_of_lieBracket {D : Set Space} {B : Space → Space}
    (hB : VacuumField D B) {a c : Space}
    (hbr : ∀ x ∈ D, VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0)
    {x₀ : Space} {r : ℝ} (hUD : ball x₀ r ⊆ D)
    (haxis : ∀ y ∈ ball x₀ r, cross a (y - c) ≠ 0)
    (hzero : (∀ y ∈ ball x₀ r, B y ≠ 0) ∨ ∀ y ∈ ball x₀ r, B y = 0) :
    ∃ ψ : Space → ℝ, ContDiffOn ℝ 2 ψ (ball x₀ r) ∧
      WeakQS B (fun y => cross a (y - c)) ψ (ball x₀ r) := by
  set U := ball x₀ r
  set K : Space → Space := fun y => cross a (y - c) with hK
  have hUo : IsOpen U := isOpen_ball
  have hBd : ∀ y ∈ D, HasFDerivAt B (fderiv ℝ B y) y := fun y hy =>
    ((hB.contDiffOn.contDiffAt (hB.isOpen.mem_nhds hy)).differentiableAt
      (by norm_num)).hasFDerivAt
  -- the one-form `⟪B × K, ·⟫`
  set V : Space → Space := fun y => cross (B y) (K y) with hV
  have hVd : ∀ y ∈ D, HasFDerivAt V
      (crossDeriv (B y) (K y) (fderiv ℝ B y) (crossBilinear a)) y := fun y hy => by
    have h := crossBilinear.hasFDerivAt_of_bilinear (hBd y hy) (hasFDerivAt_rot a c y)
    refine h.congr_fderiv ?_
    ext1 w
    simp [crossDeriv_apply, crossBilinear_apply, add_comm, hK]
  have hKd : ∀ y, HasFDerivAt K (crossBilinear a) y := hasFDerivAt_rot a c
  have hbr' : ∀ y ∈ D, fderiv ℝ B y (K y) = crossBilinear a (B y) := fun y hy => by
    have := hbr y hy
    rw [VectorField.lieBracket_eq] at this
    simp only [(hKd y).fderiv] at this
    exact sub_eq_zero.mp this
  have hcurl : ∀ y ∈ D,
      curlOp (crossDeriv (B y) (K y) (fderiv ℝ B y) (crossBilinear a)) = 0 := by
    intro y hy
    have hb := hbr' y hy
    have hdivB : divOp (fderiv ℝ B y) = 0 := hB.div_eq_zero y hy
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_curlOp_crossDeriv, divOp_crossBilinear, hdivB, hb]
    simp
  set ω : Space → Space →L[ℝ] ℝ := fun y => innerSL ℝ (V y) with hω
  have hωd : ∀ y ∈ D, HasFDerivAt ω
      ((innerSL ℝ).comp (crossDeriv (B y) (K y) (fderiv ℝ B y) (crossBilinear a))) y :=
    fun y hy => (innerSL ℝ).hasFDerivAt.comp y (hVd y hy)
  obtain ⟨f, hf⟩ := (convex_ball x₀ r).exists_forall_hasFDerivAt_of_fderiv_symmetric hUo
    (fun y hy => (hωd y (hUD hy)).differentiableAt.differentiableWithinAt)
    (fun y hy v w => by
      rw [(hωd y (hUD hy)).fderiv]
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      exact (curlOp_eq_zero_iff_inner _).1 (hcurl y (hUD hy)) v w)
  -- the flux `ψ = −f`
  have hψd : ∀ y ∈ U, HasFDerivAt (fun z => -f z) (toDual ℝ Space (-V y)) y := fun y hy => by
    refine (hf y hy).neg.congr_fderiv ?_
    ext1 w
    simp [hω]
  have hgrad : ∀ y ∈ U, gradient (fun z => -f z) y = -V y := fun y hy =>
    (hasGradientAt_iff_hasFDerivAt.mpr (hψd y hy)).gradient
  -- regularity
  have hVc : ContDiffOn ℝ 1 V U := by
    have hKc : ContDiff ℝ 1 K := by
      have : K = fun y => crossBilinear a y - crossBilinear a c :=
        funext fun y => by rw [← map_sub]; rfl
      rw [this]; fun_prop
    exact (crossBilinear.contDiff.comp_contDiffOn
      ((hB.contDiffOn.mono hUD).of_le (by norm_num))).clm_apply hKc.contDiffOn
  have hψc : ContDiffOn ℝ 2 (fun z => -f z) U := by
    have hfd : ContDiffOn ℝ ((1 : ℕ) + 1) f U := by
      refine (contDiffOn_succ_iff_fderiv_of_isOpen hUo).2
        ⟨fun y hy => (hf y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hωc : ContDiffOn ℝ 1 ω U := (innerSL ℝ).contDiff.comp_contDiffOn hVc
      exact_mod_cast hωc.congr fun y hy => (hf y hy).fderiv
    exact (by exact_mod_cast hfd : ContDiffOn ℝ 2 f U).neg
  refine ⟨fun z => -f z, hψc, ?_⟩
  -- `K(|B|) = 0`
  have hKB : ∀ y ∈ D, ⟪B y, fderiv ℝ B y (K y)⟫ = 0 := fun y hy => by
    rw [hbr' y hy, crossBilinear_apply]
    simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hnorm : ∀ y ∈ U, DifferentiableAt ℝ (fun z => ‖B z‖) y ∧
      fderiv ℝ (fun z => ‖B z‖) y (K y) = 0 := by
    intro y hy
    rcases hzero with hne | h0
    · have hn := ((hBd y (hUD hy)).differentiableAt).norm ℝ (hne y hy)
      refine ⟨hn, ?_⟩
      have h1 := hn.hasFDerivAt.pow 2
      have h2 : HasFDerivAt (fun z => ‖B z‖ ^ 2)
          ((fderivInnerCLM ℝ (B y, B y)).comp ((fderiv ℝ B y).prod (fderiv ℝ B y))) y := by
        have := (hBd y (hUD hy)).inner ℝ (hBd y (hUD hy))
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        exact (real_inner_self_eq_norm_sq (B z)).symm
      have h3 := congrArg (fun L => L (K y)) (h1.unique h2)
      simp only [smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply] at h3
      have hKB' : ⟪fderiv ℝ B y (K y), B y⟫ = 0 := by
        rw [real_inner_comm]; exact hKB y (hUD hy)
      have hb : ‖B y‖ ≠ 0 := norm_ne_zero_iff.mpr (hne y hy)
      have h4 : (2 : ℝ) * ‖B y‖ ≠ 0 := mul_ne_zero two_ne_zero hb
      have h5 : (2 * ‖B y‖) * fderiv ℝ (fun z => ‖B z‖) y (K y) = 0 := by
        simpa [hKB y (hUD hy), hKB'] using h3
      exact (mul_eq_zero.mp h5).resolve_left h4
    · have hev : (fun z => ‖B z‖) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hUo.mem_nhds hy) fun z hz => by simp [h0 z hz]
      refine ⟨(differentiableAt_const _).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      simp
  refine ⟨fun y hy => (hnorm y hy).1, fun y _ => (hasFDerivAt_rot a c y).differentiableAt,
    fun y hy => (hψd y hy).differentiableAt, haxis, fun y _ => ?_, fun y hy => ?_,
    fun y hy => (hnorm y hy).2⟩
  · rw [(hKd y).fderiv, ← divOp_eq_divergence, divOp_crossBilinear]
  · rw [hgrad y hy, neg_neg]

/-- **The converse to Proposition [rankzero], given the pole test** (paper, after Theorem
[rankrig]). If `R(B)` vanishes on a nonempty open subset `U` of the domain of an exterior vacuum
field, then on some ball in `U` the field is weakly quasisymmetric with generator the rotation
`K y = a × (y − c)`, `a ≠ 0`, of Theorem [rankrig] and a `C²` flux. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exists_ball_weakQS_of_rank_of_poleTest
    (hP : PoleTest) {D U : Set Space} {B : Space → Space} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hU : IsOpen U) (hUD : U ⊆ D)
    {x₀ : Space} (hx₀ : x₀ ∈ U) (hU0 : ∀ x ∈ U, rankForm B x = 0) :
    ∃ c a : Space, a ≠ 0 ∧ ∃ x r, 0 < r ∧ ball x r ⊆ U ∧ ∃ ψ : Space → ℝ,
      ContDiffOn ℝ 2 ψ (ball x r) ∧ WeakQS B (fun y => cross a (y - c)) ψ (ball x r) := by
  obtain ⟨c, a, ha, h⟩ := hB.rank_rigidity_of_poleTest hP hD hR hext hdec hne hU hUD hx₀ hU0
  refine ⟨c, a, ha, ?_⟩
  have hBc : ContinuousOn B D := hB.contDiffOn.continuousOn
  have hKc : Continuous fun y => cross a (y - c) := by
    have : (fun y => cross a (y - c)) = fun y => crossBilinear a y - crossBilinear a c :=
      funext fun y => by rw [← map_sub]; rfl
    rw [this]; fun_prop
  -- an open set `W ⊆ U` on which `B` has no zeros or vanishes identically
  obtain ⟨W, hWo, hWU, hWne, hWB⟩ : ∃ W : Set Space, IsOpen W ∧ W ⊆ U ∧ W.Nonempty ∧
      ((∀ y ∈ W, B y ≠ 0) ∨ ∀ y ∈ W, B y = 0) := by
    by_cases hex : ∃ y ∈ U, B y ≠ 0
    · obtain ⟨y, hyU, hy⟩ := hex
      refine ⟨U ∩ {z | B z ≠ 0}, (hBc.mono hUD).isOpen_inter_preimage hU isOpen_ne,
        inter_subset_left, ⟨y, hyU, hy⟩, Or.inl fun z hz => hz.2⟩
    · simp only [not_exists, not_and, not_not] at hex
      exact ⟨U, hU, subset_rfl, ⟨x₀, hx₀⟩, Or.inr hex⟩
  obtain ⟨w, hw⟩ := hWne
  obtain ⟨z, hzW, hz⟩ := exists_mem_cross_ne hWo hw ha c
  have hW' : IsOpen (W ∩ {y | cross a (y - c) ≠ 0}) := hWo.inter (isOpen_ne_fun hKc
    continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW' z ⟨hzW, hz⟩
  refine ⟨z, r, hr, fun y hy => hWU (hball hy).1, ?_⟩
  exact weakQS_rotation_of_lieBracket hB (fun x hx => (h x hx).1)
    (fun y hy => hUD (hWU (hball hy).1)) (fun y hy => (hball hy).2)
    (hWB.imp (fun h y hy => h y (hball hy).1) (fun h y hy => h y (hball hy).1))

end PlasmaLean.Fields.PoleJet
