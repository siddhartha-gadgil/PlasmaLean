/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DommaschkQA2RRankCheck00
public import PlasmaLean.Design.DommaschkQA2RRankCheck01
public import PlasmaLean.Design.DommaschkQA2RRankCheck02
public import PlasmaLean.Design.DommaschkQA2RRankCheck10
public import PlasmaLean.Design.DommaschkQA2RRankCheck11
public import PlasmaLean.Design.DommaschkQA2RRankCheck12
public import PlasmaLean.Design.DommaschkQA2RRankCheck20
public import PlasmaLean.Design.DommaschkQA2RRankCheck21
public import PlasmaLean.Design.DommaschkQA2RRankCheck22
public import PlasmaLean.Design.DommaschkQA2RSharpData
public import PlasmaLean.Theory.Fields.RankSharp
public import PlasmaLean.Theory.Fields.StrongToWeak
public import PlasmaLean.Theory.Fields.QSContinuation

/-!
# The QA2R field is quasisymmetric on no open set

For the QA2R field `B = field candidate` (`DommaschkQA2R`, the exact rational Dommaschk vacuum
field on `D_* = {x² + y² > 0}`) at `x_* = (1, 0, 1/32)` (exterior-rigidity paper,
§[example]; bracketed names are the paper's LaTeX labels):

* **`rank_interval`**: `0.194678178521 < R(B)(x_*) < 0.194678178522`. The `120` derivatives
  `∂_α B_i(x_*)`, `|α| ≤ 3`, are exact rationals (`tab`, kernel-checked in
  `DommaschkQA2RRankCheck00`–`22`) and `R(B)(x_*) = rankQ tab` (`RankJet.rankForm_eq_rankQ`);
* **`no_QA2R_patch`**: `B` is weakly quasisymmetric (`WeakQS`, `C²` potential) on no nonempty
  open subset of `D_*` (`D_*` is connected, `isPreconnected_domain`; rank identity and analytic
  continuation, `VacuumField.rankForm_eq_zero_of_weakQS`);
* **`no_QA2R_strong_patch`**: nor strongly quasisymmetric (`StrongQS`, via `strong_to_weak` on
  the open set where `B ≠ 0`);
* **`sharp_value`**, **`sharp_interval`**: the least value `μ_*` of
  `μ(u) = max(|u · ∇q|, |u · ∇p|, |u · ∇w|)` on unit vectors at `x_*` is `(‖N 𝟙‖)⁻¹`,
  `N = M(x_*)⁻¹`, and `0.012892288699 < μ_* < 0.012892288700`;
* **`qa2r_separation`**, **`qa2r_separation_small`** (paper, [separation]): for a constant unit
  `u ⊥ ∇|B|(x_*)` (`exists_perp`), `ξ = u` and `ψ(x) = −(B(x_*) × u) · x`, the residuals
  `div ξ`, `B × ξ + ∇ψ`, `ξ · ∇|B|` vanish at `x_*` (the first everywhere) and are `≤ δ` on a
  ball about `x_*`, although `μ(u) ≥ μ_* > 0`.

On-demand module (its imports `DommaschkQA2RRankCheck*` are heavy kernel checks, about 6 GB
each, built alone); checked by `scripts/check_axioms_heavy.lean`.
-/

open scoped RealInnerProductSpace Topology
open InnerProductSpace

public section
noncomputable section
namespace PlasmaLean.Design.DommaschkQA2R
open PlasmaLean.Fields PlasmaLean.Fields.CylAlgebra PlasmaLean.Fields.RankJet
open PlasmaLean.Fields.QSRank PlasmaLean.Fields.QSLinear PlasmaLean.Vacuum WithLp

/-! ## The jets at `x_*` -/

theorem tab_check (i c : Fin 3) : ((chunk c).all fun α => jvQ i α == tab i α) = true := by
  fin_cases i <;> fin_cases c
  exacts [tab_check_00, tab_check_01, tab_check_02, tab_check_10, tab_check_11, tab_check_12,
    tab_check_20, tab_check_21, tab_check_22]

/-- **The `120` jets of the QA2R field at `x_*`** are the tabulated rationals. -/
theorem G_xstar_tab (i : Fin 3) (α : List (Fin 3)) (hα : α.length ≤ 3) :
    G i α xstar = (tab i α : ℝ) :=
  G_xstar_eq_of_check tab_check i α hα

theorem field_eqOn :
    ∀ y ∈ CylAlgebra.domain, field candidate y = toLp 2 ![G 0 [] y, G 1 [] y, G 2 [] y] :=
  fun y _ => field_eq y

/-- `R(B)(x_*)` is the rational number `rankQ tab`. -/
theorem rankForm_xstar : rankForm (field candidate) xstar = (rankQ tab : ℝ) :=
  rankForm_eq_rankQ isOpen_domain isJet field_eqOn xstar_mem G_xstar_tab

theorem rankQ_bounds : (194678178521 / 1000000000000 : ℚ) < rankQ tab ∧
    rankQ tab < 194678178522 / 1000000000000 := by
  kernel_fact

/-- **Theorem [point] (paper): `0.194678178521 < R(B)(x_*) < 0.194678178522`** for the QA2R field at
`x_* = (1, 0, 1/32)`. -/
theorem rank_interval : (0.194678178521 : ℝ) < rankForm (field candidate) xstar ∧
    rankForm (field candidate) xstar < 0.194678178522 := by
  rw [rankForm_xstar]
  obtain ⟨h1, h2⟩ := rankQ_bounds
  have e1 : (0.194678178521 : ℝ) = ((194678178521 / 1000000000000 : ℚ) : ℝ) := by norm_num
  have e2 : (0.194678178522 : ℝ) = ((194678178522 / 1000000000000 : ℚ) : ℝ) := by norm_num
  rw [e1, e2]
  exact ⟨Rat.cast_lt.mpr h1, Rat.cast_lt.mpr h2⟩

/-! ## No quasisymmetric patch -/

/-- **`D_* = {x² + y² > 0}` is connected**: it is the image of `(0, ∞) × ℝ × ℝ` under cylindrical
coordinates. -/
theorem isPreconnected_domain : IsPreconnected CylAlgebra.domain := by
  let f : ℝ × ℝ × ℝ → Space := fun p =>
    toLp 2 ![p.1 * Real.cos p.2.1, p.1 * Real.sin p.2.1, p.2.2]
  have hf : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_fst.mul (Real.continuous_cos.comp (continuous_fst.comp continuous_snd)))
    · exact (continuous_fst.mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)))
    · exact continuous_snd.comp continuous_snd
  have himg : f '' (Set.Ioi 0 ×ˢ Set.univ) = CylAlgebra.domain := by
    ext y
    constructor
    · rintro ⟨⟨r, φ, z⟩, ⟨hr, -⟩, rfl⟩
      change 0 < r2 _
      simp only [r2, f, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hr' : 0 < r := hr
      nlinarith [Real.sin_sq_add_cos_sq φ, mul_pos hr' hr']
    · intro hy
      change 0 < r2 y at hy
      set w : ℂ := ⟨y 0, y 1⟩ with hw
      have hw0 : w ≠ 0 := by
        intro h0
        have h0' : y 0 = 0 ∧ y 1 = 0 := ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
        simp [r2, h0'.1, h0'.2] at hy
      refine ⟨(‖w‖, Complex.arg w, y 2), ⟨norm_pos_iff.mpr hw0, trivial⟩, ?_⟩
      ext i
      fin_cases i
      · simp [f, Complex.norm_mul_cos_arg, hw]
      · simp [f, Complex.norm_mul_sin_arg, hw]
      · simp [f]
  rw [← himg]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image f hf.continuousOn

/-- **Corollary [noqa] (paper), weak form**: the QA2R field is weakly quasisymmetric on no nonempty
open subset of `D_*`. -/
theorem no_QA2R_patch {T : Set Space} {ξ : Space → Space} {ψ : Space → ℝ}
    (hTD : T ⊆ CylAlgebra.domain) (hT : IsOpen T) (hne : T.Nonempty)
    (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) : ¬ WeakQS (field candidate) ξ ψ T := by
  intro h
  obtain ⟨x₀, hx₀⟩ := hne
  have h0 := (field_vacuum candidate).rankForm_eq_zero_of_weakQS isPreconnected_domain hTD hT
    hx₀ h hψ xstar xstar_mem
  have h1 := rank_interval.1
  rw [h0] at h1
  norm_num at h1

theorem tab_one_pos : (0 : ℚ) < tab 1 [] := by kernel_fact

/-- `B(x_*) ≠ 0` (its `y`-component is the positive rational `tab 1 []`). -/
theorem field_xstar_ne : field candidate xstar ≠ 0 := by
  intro h
  have h1 : field candidate xstar 1 = (tab 1 [] : ℝ) := by
    rw [field_eq]
    simpa using G_xstar_tab 1 [] (by simp)
  rw [h] at h1
  have h2 : (0 : ℝ) < tab 1 [] := Rat.cast_pos.mpr tab_one_pos
  simp at h1
  linarith

/-- **Corollary [noqa] (paper), strong form**: the QA2R field is strongly quasisymmetric on no
nonempty open subset of `D_*`. -/
theorem no_QA2R_strong_patch {T : Set Space} {u : Space → Space} {ψ : Space → ℝ}
    {Cs : ℝ → ℝ} (hTD : T ⊆ CylAlgebra.domain) (hT : IsOpen T) (hne : T.Nonempty) :
    ¬ StrongQS (field candidate) u ψ Cs T := by
  intro h
  have hB := field_vacuum candidate
  have hex : ∃ x ∈ T, field candidate x ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ x ∈ T, field candidate x = 0 := fun x hx => by
      by_contra hx0
      exact hcon ⟨x, hx, hx0⟩
    obtain ⟨x₀, hx₀⟩ := hne
    have hev : field candidate =ᶠ[𝓝 x₀] 0 :=
      Filter.eventually_of_mem (hT.mem_nhds hx₀) fun y hy => hcon' y hy
    exact field_xstar_ne (hB.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_domain (hTD hx₀) hev xstar_mem)
  obtain ⟨x₁, hx₁T, hx₁⟩ := hex
  have hcont : ContinuousOn (field candidate) T := fun y hy =>
    (hB.differentiableAt (hTD hy)).continuousAt.continuousWithinAt
  have hT' : IsOpen {x | x ∈ T ∧ field candidate x ≠ 0} :=
    hcont.isOpen_inter_preimage hT isOpen_ne
  have h' : StrongQS (field candidate) u ψ Cs {x | x ∈ T ∧ field candidate x ≠ 0} :=
    ⟨fun x hx => h.u_diff x hx.1, fun x hx => h.u_ne x hx.1, fun x hx => h.psi_contDiff x hx.1,
      h.Cs_diff, fun x hx => h.cross_eq x hx.1, fun x hx => h.inner_eq x hx.1,
      fun x hx => h.div_eq x hx.1⟩
  have hT'D : {x | x ∈ T ∧ field candidate x ≠ 0} ⊆ CylAlgebra.domain := fun x hx => hTD hx.1
  have hw := h'.weakQS hB hT'D hT' fun x hx => hx.2
  exact no_QA2R_patch hT'D hT' ⟨x₁, hx₁T, hx₁⟩
    (fun x hx => h.psi_contDiff x hx.1) hw

/-! ## The sharp constant `μ_*` -/

/-- The rational matrix `M(x_*)`, rows `∇q, ∇p, ∇w`. -/
@[expose] def Mrow (k j : Fin 3) : ℚ := rowQ tab (![qE, pE, wE] k) j

theorem NM_check : ∀ i j : Fin 3,
    Ninv i 0 * Mrow 0 j + Ninv i 1 * Mrow 1 j + Ninv i 2 * Mrow 2 j =
      if i = j then 1 else 0 := by
  kernel_fact

theorem MN_check : ∀ i j : Fin 3,
    Mrow i 0 * Ninv 0 j + Mrow i 1 * Ninv 1 j + Mrow i 2 * Ninv 2 j =
      if i = j then 1 else 0 := by
  kernel_fact

theorem gram_check : ∀ k l : Fin 3,
    0 ≤ Ninv 0 k * Ninv 0 l + Ninv 1 k * Ninv 1 l + Ninv 2 k * Ninv 2 l := by
  kernel_fact

/-- `S = ‖N 𝟙‖²` (rational). -/
@[expose] def Ssq : ℚ :=
  (Ninv 0 0 + Ninv 0 1 + Ninv 0 2) ^ 2 + (Ninv 1 0 + Ninv 1 1 + Ninv 1 2) ^ 2 +
    (Ninv 2 0 + Ninv 2 1 + Ninv 2 2) ^ 2

/-- `μ(u) = max(|u · ∇q|, |u · ∇p|, |u · ∇w|)` at `x_*`. -/
@[expose] def mu (u : Space) : ℝ :=
  muOf (gradient (qB (field candidate)) xstar) (gradient (pB (field candidate)) xstar)
    (gradient (wB (field candidate)) xstar) u

/-- `μ_* = (‖N 𝟙‖)⁻¹`. -/
@[expose] def muStar : ℝ := (Real.sqrt (Ssq : ℝ))⁻¹

/-- **The sharp constant (paper, eq. [sharp])**: `μ_*` is the least value of `μ` on unit
vectors. -/
theorem sharp_value : IsLeast {m | ∃ u : Space, ‖u‖ = 1 ∧ m = mu u} muStar := by
  obtain ⟨hq, hp, hw⟩ := gradient_eq_rowQ isOpen_domain isJet field_eqOn xstar_mem G_xstar_tab
  have hS : (Ssq : ℝ) = ∑ i, (∑ k, (Ninv i k : ℝ)) ^ 2 := by
    simp [Ssq, Fin.sum_univ_three]
  have hL := isLeast_muOf (m := fun k j => (Mrow k j : ℝ)) (n := fun i k => (Ninv i k : ℝ))
    hq hp hw
    (fun i j => by
      have := NM_check i j
      simp only [Fin.sum_univ_three]
      split_ifs at this ⊢ <;> exact_mod_cast this)
    (fun i j => by
      have := MN_check i j
      simp only [Fin.sum_univ_three]
      split_ifs at this ⊢ <;> exact_mod_cast this)
    (fun k l => by
      have := gram_check k l
      simp only [Fin.sum_univ_three]
      exact_mod_cast this)
  rw [← hS] at hL
  exact hL

theorem Ssq_bounds : (10000000000 / 128922887 : ℚ) ^ 2 < Ssq ∧
    Ssq < (1000000000000 / 12892288699 : ℚ) ^ 2 := by
  kernel_fact

/-- **`0.012892288699 < μ_* < 0.012892288700`** (paper, eq. [sharp]). -/
theorem sharp_interval : (0.012892288699 : ℝ) < muStar ∧ muStar < 0.0128922887 := by
  obtain ⟨h1, h2⟩ := Ssq_bounds
  have h1' : ((10000000000 / 128922887 : ℚ) : ℝ) ^ 2 < (Ssq : ℝ) := by exact_mod_cast h1
  have h2' : (Ssq : ℝ) < ((1000000000000 / 12892288699 : ℚ) : ℝ) ^ 2 := by exact_mod_cast h2
  have hS : 0 < (Ssq : ℝ) := lt_of_le_of_lt (sq_nonneg _) h1'
  have hsq := Real.sqrt_pos.mpr hS
  constructor
  · rw [muStar, lt_inv_comm₀ (by norm_num) hsq, Real.sqrt_lt' (by norm_num)]
    convert h2' using 2
    norm_num
  · rw [muStar, inv_lt_comm₀ hsq (by norm_num), Real.lt_sqrt (by norm_num)]
    convert h1' using 2
    norm_num

theorem muStar_pos : 0 < muStar := lt_trans (by norm_num) sharp_interval.1

/-! ## Small residuals without quasisymmetry (paper, [separation]) -/

/-- The gradient of `ψ(x) = −a · x` is `−a`. -/
theorem gradient_neg_inner (a x : Space) : gradient (fun y => -⟪a, y⟫) x = -a := by
  have h : HasFDerivAt (fun y => -⟪a, y⟫) (-(innerSL ℝ a)) x :=
    ((innerSL ℝ a).hasFDerivAt).neg
  have hg : HasGradientAt (fun y => -⟪a, y⟫) (-a) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h.congr_fderiv ?_
    ext v
    simp
  exact hg.gradient

/-- **Paper, [separation]**: for a unit vector `u ⊥ ∇|B|(x_*)`, the constant generator `ξ = u` and
`ψ(x) = −(B(x_*) × u) · x` have `div ξ = 0` everywhere and `B × ξ + ∇ψ = 0`, `ξ · ∇|B| = 0` at
`x_*`, although `μ(u) ≥ μ_* > 0`. -/
theorem qa2r_separation (u : Space) (hu : ‖u‖ = 1)
    (hperp : ⟪gradient (fun y => ‖field candidate y‖) xstar, u⟫ = 0) :
    (∀ x, divergence (fderiv ℝ (fun _ : Space => u) x) = 0) ∧
    cross (field candidate xstar) u +
        gradient (fun x => -⟪cross (field candidate xstar) u, x⟫) xstar = 0 ∧
    qsError (field candidate) (fun _ => u) xstar = 0 ∧
    0 < muStar ∧ muStar ≤ mu u := by
  refine ⟨fun x => by simp [divergence], ?_, ?_, muStar_pos, sharp_value.2 ⟨u, hu, rfl⟩⟩
  · rw [gradient_neg_inner, add_neg_cancel]
  · rw [qsError, ← inner_gradient_left]
    exact hperp

/-- A unit vector orthogonal to any given vector. -/
theorem exists_perp (g : Space) : ∃ u : Space, ‖u‖ = 1 ∧ ⟪g, u⟫ = 0 := by
  have key : ∃ w : Space, w ≠ 0 ∧ ⟪g, w⟫ = 0 := by
    by_cases h01 : g 0 = 0 ∧ g 1 = 0
    · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
      rw [inner_coords]; simp [h01.1]
    · refine ⟨toLp 2 ![g 1, -g 0, 0], fun h0 => h01 ?_, ?_⟩
      · have e0 := congrFun (congrArg ofLp h0) 0
        have e1 := congrFun (congrArg ofLp h0) 1
        exact ⟨by simpa using e1, by simpa using e0⟩
      · rw [inner_coords]; simp; ring
  obtain ⟨w, hw, hgw⟩ := key
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · rw [inner_smul_right, hgw, mul_zero]

/-- **The residuals are small near `x_*`** (paper, [separation]): for every `δ > 0` there is a ball
about `x_*` on which `|B × ξ + ∇ψ| ≤ δ` and `|ξ · ∇|B|| ≤ δ`. -/
theorem qa2r_separation_small (u : Space)
    (hperp : ⟪gradient (fun y => ‖field candidate y‖) xstar, u⟫ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball xstar ρ,
      ‖cross (field candidate y) u +
          gradient (fun x => -⟪cross (field candidate xstar) u, x⟫) y‖ ≤ δ ∧
        |qsError (field candidate) (fun _ => u) y| ≤ δ := by
  have hB := field_vacuum candidate
  have hBx : ContDiffAt ℝ 2 (field candidate) xstar :=
    hB.contDiffOn.contDiffAt (hB.isOpen.mem_nhds xstar_mem)
  -- `ρ₂(y) = B(y) × u − B(x_*) × u` is continuous, zero at `x_*`
  have hc2 : ContinuousAt (fun y => cross (field candidate y) u -
      cross (field candidate xstar) u) xstar := by
    have : Continuous fun b : Space => cross b u := by
      have h := crossBilinear.continuous.clm_apply (continuous_const (y := u))
      simpa [crossBilinear_apply] using h
    exact (this.continuousAt.comp hBx.continuousAt).sub continuousAt_const
  -- `ρ₃(y) = D|B|(y) u` is continuous, zero at `x_*`
  have hn : ContDiffAt ℝ 2 (fun y => ‖field candidate y‖) xstar := hBx.norm ℝ field_xstar_ne
  have hc3 : ContinuousAt (fun y => fderiv ℝ (fun z => ‖field candidate z‖) y u) xstar :=
    ((hn.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
  obtain ⟨ρ₂, hρ₂, h₂⟩ := Metric.continuousAt_iff.mp hc2 δ hδ
  obtain ⟨ρ₃, hρ₃, h₃⟩ := Metric.continuousAt_iff.mp hc3 δ hδ
  refine ⟨min ρ₂ ρ₃, lt_min hρ₂ hρ₃, fun y hy => ⟨?_, ?_⟩⟩
  · have := h₂ (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _))
    rw [sub_self, dist_zero_right] at this
    rw [gradient_neg_inner, ← sub_eq_add_neg]
    exact this.le
  · have := h₃ (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _))
    have h0 : fderiv ℝ (fun z => ‖field candidate z‖) xstar u = 0 := by
      rw [← inner_gradient_left]; exact hperp
    rw [h0, Real.dist_eq, sub_zero] at this
    exact this.le

end PlasmaLean.Design.DommaschkQA2R
