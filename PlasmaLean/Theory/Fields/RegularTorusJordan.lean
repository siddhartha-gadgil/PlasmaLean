/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.RegularTorus
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
public import TauCeti.Analysis.Contour.Winding.Number.Degree

/-!
# Regular level tori with simple sections (paper, Proposition [regular])

`fieldTorus_of_regular_level_winding` assumes a continuous polar angle `Θ` of each section about
the reference point, winding `ε = ±1` times in `u` and `h` times in `φ`. Here that hypothesis is
replaced by the paper's: **each section `u ↦ (R, Z)(u, φ)` is a simple closed curve and the
reference point lies in a bounded component of the complement of its trace**
(`fieldTorus_of_regular_level_jordan`).

* `exists_angle_lift`: a nowhere-zero continuous `g : ℝ × ℝ → ℂ` has a continuous argument
  (Mathlib's continuous logarithm on a simply connected set).
* `exists_int_shift`: if moreover `g (p + v) = g p`, the argument changes by a fixed multiple of
  `2π` under `p ↦ p + v`.
* `lift_sub_eq_of_simple`: the argument of a `C¹` simple closed curve about a point in a bounded
  component of the complement changes by `±2π` over one period (the winding number is the degree
  of the direction loop, TauCeti `windingNumber_eq_degree_of_eq_div_norm`, and equals `±1` by the
  Jordan index theorem, TauCeti `windingNumber_eq_jordanSign_of_mem_filledHull_sdiff`).
-/

@[expose] public section

namespace PlasmaLean.Forms

open Set Filter Topology Real Complex
open scoped RealInnerProductSpace Gradient

/-- A nowhere-zero continuous function on the plane has a continuous argument. -/
theorem exists_angle_lift {g : ℝ × ℝ → ℂ} (hg : Continuous g) (h0 : ∀ p, g p ≠ 0) :
    ∃ Θ : ℝ × ℝ → ℝ, Continuous Θ ∧ ∀ p, g p = (‖g p‖ : ℂ) * Complex.exp (Θ p * I) := by
  have hU : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
    have := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨f, hfc, hf⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU isOpen_univ
    hg.continuousOn (by rintro ⟨p, -, hp⟩; exact h0 p hp)
  have hfc' : Continuous f := continuousOn_univ.mp hfc
  refine ⟨fun p => (f p).im, Complex.continuous_im.comp hfc', fun p => ?_⟩
  have hp : g p = Complex.exp (f p) := (hf (mem_univ p)).symm
  have hn : ‖g p‖ = Real.exp (f p).re := by rw [hp, Complex.norm_exp]
  rw [hn, hp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  exact (Complex.re_add_im (f p)).symm

/-- A continuous real function on the plane with integer values is constant. -/
theorem const_of_int_valued {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hZ : ∀ p, ∃ n : ℤ, F p = n)
    (p q : ℝ × ℝ) : F p = F q := by
  obtain ⟨m, hm⟩ := hZ p
  obtain ⟨n, hn⟩ := hZ q
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ q)
      hF.continuousOn (show (m : ℝ) + 1 / 2 ∈ Icc (F p) (F q) from by
        rw [hm, hn] at hlt ⊢
        have h' : m + 1 ≤ n := by exact_mod_cast hlt
        have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h'
        constructor <;> linarith)
    obtain ⟨k, hk⟩ := hZ r
    rw [hk] at hr
    have h1 : m < k := by exact_mod_cast (by linarith : (m : ℝ) < k)
    have h2 : k < m + 1 := by exact_mod_cast (by push_cast; linarith : (k : ℝ) < (m + 1 : ℤ))
    omega
  · obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ q) (mem_univ p)
      hF.continuousOn (show (n : ℝ) + 1 / 2 ∈ Icc (F q) (F p) from by
        rw [hm, hn] at hlt ⊢
        have h' : n + 1 ≤ m := by exact_mod_cast hlt
        have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h'
        constructor <;> linarith)
    obtain ⟨k, hk⟩ := hZ r
    rw [hk] at hr
    have h1 : n < k := by exact_mod_cast (by linarith : (n : ℝ) < k)
    have h2 : k < n + 1 := by exact_mod_cast (by push_cast; linarith : (k : ℝ) < (n + 1 : ℤ))
    omega

/-- Equal nonzero values with the same norm have arguments differing by a multiple of `2π`. -/
theorem exists_int_of_polar_eq {z w : ℂ} {a b : ℝ} (hz : z ≠ 0)
    (ha : z = (‖z‖ : ℂ) * Complex.exp (a * I)) (hb : w = (‖w‖ : ℂ) * Complex.exp (b * I))
    (hzw : w = z) : ∃ n : ℤ, b = a + n * (2 * π) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have he : Complex.exp (b * I) = Complex.exp (a * I) := by
    rw [hzw] at hb
    exact mul_left_cancel₀ hn (hb.symm.trans ha)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [Complex.mul_im] using this

/-- **The argument changes by a fixed multiple of `2π` along a period of `g`.** -/
theorem exists_int_shift {g : ℝ × ℝ → ℂ} {Θ : ℝ × ℝ → ℝ} (hΘc : Continuous Θ)
    (h0 : ∀ p, g p ≠ 0) (hΘ : ∀ p, g p = (‖g p‖ : ℂ) * Complex.exp (Θ p * I)) (v : ℝ × ℝ)
    (hv : ∀ p, g (p + v) = g p) : ∃ k : ℤ, ∀ p, Θ (p + v) = Θ p + k * (2 * π) := by
  have hZ : ∀ p, ∃ n : ℤ, (Θ (p + v) - Θ p) / (2 * π) = n := fun p => by
    obtain ⟨n, hn⟩ := exists_int_of_polar_eq (h0 p) (hΘ p) (hΘ (p + v)) (hv p)
    exact ⟨n, by rw [hn]; field_simp; ring⟩
  have hF : Continuous fun p => (Θ (p + v) - Θ p) / (2 * π) :=
    ((hΘc.comp (continuous_id.add continuous_const)).sub hΘc).div_const _
  obtain ⟨k, hk⟩ := hZ 0
  refine ⟨k, fun p => ?_⟩
  have := (const_of_int_valued hF hZ p 0).trans hk
  field_simp at this
  linarith

open TauCeti.Contour in
/-- **The argument of a simple closed curve changes by `±2π`** about a point in a bounded
component of the complement of its trace. -/
theorem lift_sub_eq_of_simple {γ : ℝ → ℂ} {z : ℂ} {θ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hcl : γ (2 * π) = γ 0) (hinj : InjOn γ (Ico 0 (2 * π)))
    (hz : z ∉ γ '' Icc 0 (2 * π))
    (hb : Bornology.IsBounded (connectedComponentIn (γ '' Icc 0 (2 * π))ᶜ z))
    (hθc : Continuous θ) (hθ : ∀ t, γ t - z = (‖γ t - z‖ : ℂ) * Complex.exp (θ t * I)) :
    θ (2 * π) - θ 0 = 2 * π ∨ θ (2 * π) - θ 0 = -(2 * π) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  set c₁ : ℝ → ℂ := fun t => γ (2 * π * t) with hc₁
  have hc₁d : ContDiff ℝ 1 c₁ := hγ.comp (contDiff_const.mul contDiff_id)
  have hmap : ∀ t ∈ Icc (0 : ℝ) 1, 2 * π * t ∈ Icc 0 (2 * π) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have himg : c₁ '' Icc 0 1 = γ '' Icc 0 (2 * π) := by
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, hmap t ht, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s / (2 * π), ⟨div_nonneg hs.1 hpi.le, (div_le_one hpi).2 hs.2⟩, ?_⟩
      simp only [hc₁]
      congr 1
      field_simp
  have hne : ∀ s ∈ Icc 0 (2 * π), γ s - z ≠ 0 := fun s hs h =>
    hz ⟨s, hs, sub_eq_zero.mp h⟩
  have hdir : ∀ s ∈ Icc 0 (2 * π), Complex.exp (θ s * I) = (γ s - z) / (‖γ s - z‖ : ℂ) :=
    fun s hs => by
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne s hs))), mul_comm]
      exact (hθ s).symm
  have h0mem : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, hpi.le⟩
  have h2mem : 2 * π ∈ Icc 0 (2 * π) := ⟨hpi.le, le_rfl⟩
  let P : Path (γ 0) (γ 0) :=
    { toFun := fun t => c₁ t
      continuous_toFun := hc₁d.continuous.comp continuous_subtype_val
      source' := by simp [hc₁]
      target' := by simp [hc₁, hcl] }
  have hθ₁ : Continuous fun t : unitInterval => θ (2 * π * t) :=
    hθc.comp (continuous_const.mul continuous_subtype_val)
  let p : Path (Circle.exp (θ 0)) (Circle.exp (θ 0)) :=
    { toFun := fun t => Circle.exp (θ (2 * π * t))
      continuous_toFun := Circle.exp.continuous.comp hθ₁
      source' := by simp
      target' := by
        apply Subtype.ext
        simp only [Set.Icc.coe_one, mul_one, Circle.coe_exp]
        rw [hdir _ h2mem, hdir _ h0mem, hcl] }
  have hext : ∀ t ∈ Icc (0 : ℝ) 1, P.extend t = c₁ t := fun t ht => by
    rw [Path.extend_apply P ht]
    rfl
  have hPC1 : TauCeti.IsPiecewiseC1On P.extend 0 1 := by
    refine TauCeti.isPiecewiseC1On_iff.mpr
      ⟨P.continuous_extend.continuousOn, ∅, by simp, fun c d hcd _ => ?_⟩
    refine hc₁d.contDiffOn.congr fun t ht => hext t ?_
    have := hcd ht
    rwa [uIcc_of_le zero_le_one] at this
  have havoid : ∀ t : unitInterval, P t ≠ z := fun t h =>
    hz ⟨_, hmap t t.2, h⟩
  have hp : ∀ t : unitInterval, (p t : ℂ) = (P t - z) / (‖P t - z‖ : ℂ) := fun t => by
    change (Circle.exp (θ (2 * π * t)) : ℂ) = (c₁ t - z) / (‖c₁ t - z‖ : ℂ)
    rw [Circle.coe_exp, hdir _ (hmap t t.2)]
  have hdeg := windingNumber_eq_degree_of_eq_div_norm P p hPC1 havoid hp
  have hsub := Circle.sub_eq_degree_mul p hθ₁ fun _ => rfl
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero] at hsub
  -- the Jordan index theorem for `c₁`
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc₁d.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1)
  have hlip : LipschitzOnWith (Real.toNNReal C) c₁ (uIcc 0 1) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_uIcc 0 1)
      (fun t _ => ((hc₁d.differentiable one_ne_zero) t).hasDerivAt.hasDerivWithinAt)
      fun t ht => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    rw [uIcc_of_le zero_le_one] at ht
    exact (hC t ht).trans (Real.le_coe_toNNReal C)
  have hac := hlip.absolutelyContinuousOnInterval
  have hcl₁ : c₁ 0 = c₁ 1 := by simp [hc₁, hcl]
  have hinj₁ : InjOn c₁ (Ico 0 1) := fun s hs t ht h => by
    have hs' : 2 * π * s ∈ Ico 0 (2 * π) := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have ht' : 2 * π * t ∈ Ico 0 (2 * π) := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    exact mul_left_cancel₀ hpi.ne' (hinj hs' ht' h)
  have hzmem : z ∈ TauCeti.filledHull (c₁ '' uIcc 0 1) \ c₁ '' uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one, himg]
    exact ⟨TauCeti.mem_filledHull_iff.mpr hb, hz⟩
  have hJ := hac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff zero_lt_one hcl₁ hinj₁ hzmem
  have hcongr : windingNumber P.extend 0 1 z = windingNumber c₁ 0 1 z :=
    windingNumber_congr_curve fun t ht => hext t (by
      rw [Set.uIoo_of_le zero_le_one] at ht
      exact Ioo_subset_Icc_self ht)
  have hdj : Circle.degree p = jordanSign c₁ 0 1 := by
    have := hdeg.symm.trans (hcongr.trans hJ)
    exact_mod_cast this
  rcases hac.jordanSign_eq_one_or_neg_one zero_lt_one hcl₁ hinj₁ with h | h
  · left
    rw [hsub, hdj, h]
    simp
  · right
    rw [hsub, hdj, h]
    simp

open PlasmaLean.Vacuum PlasmaLean.Fields PlasmaLean.Contract PlasmaLean.Fields.PoleJet

variable {R Z : ℝ → ℝ → ℝ} {s : Space → ℝ} {B : Space → Space} {U : Set Space} {c : ℝ}

/-- **Regular level tori are field tori** (paper, Proposition [regular]; simple-section form).

As `fieldTorus_of_regular_level_winding`, with its polar-angle hypotheses replaced by the paper's:
each section `u ↦ (R, Z)(u, φ)` is a simple closed curve (injective on `[0, 2π)`), and the
continuous periodic reference point `(R₀, Z₀)(φ)` lies off the section in a bounded component of
the complement. Then for some `ε = ±1` and `h ∈ ℤ` the surface is, after reparametrising `u`, a
field torus with rotational transform `ι = h − ε Q / P`. -/
theorem fieldTorus_of_regular_level_jordan {R₀ Z₀ : ℝ → ℝ}
    (hT : PeriodicC2Torus R Z) (hpos : ∀ u φ, 0 < R u φ)
    (himm : ∀ p, cross (fderiv ℝ (torusMap R Z) p (1, 0)) (fderiv ℝ (torusMap R Z) p (0, 1)) ≠ 0)
    (hUo : IsOpen U) (hKU : ∀ p, torusMap R Z p ∈ U) (hB : ContDiffOn ℝ 1 B U)
    (hdiv : ∀ x ∈ U, fieldDiv B x = 0) (hs : ContDiffOn ℝ 2 s U)
    (hBs : ∀ x ∈ U, ⟪B x, ∇ s x⟫ = 0) (hsK : ∀ p, s (torusMap R Z p) = c)
    (hds : ∀ p, ∇ s (torusMap R Z p) ≠ 0) (hφ : ∀ p, ⟪B (torusMap R Z p), ePhi p.2⟫ ≠ 0)
    (hR₀ : Continuous R₀) (hZ₀ : Continuous Z₀) (hpR₀ : ∀ φ, R₀ (φ + 2 * π) = R₀ φ)
    (hpZ₀ : ∀ φ, Z₀ (φ + 2 * π) = Z₀ φ)
    (hsimple : ∀ φ, InjOn (fun u => (⟨R u φ, Z u φ⟩ : ℂ)) (Ico 0 (2 * π)))
    (hout : ∀ φ, (⟨R₀ φ, Z₀ φ⟩ : ℂ) ∉ (fun u => (⟨R u φ, Z u φ⟩ : ℂ)) '' Icc 0 (2 * π))
    (hbdd : ∀ φ, Bornology.IsBounded (connectedComponentIn
      ((fun u => (⟨R u φ, Z u φ⟩ : ℂ)) '' Icc 0 (2 * π))ᶜ ⟨R₀ φ, Z₀ φ⟩)) :
    ∃ ε h : ℤ, (ε = 1 ∨ ε = -1) ∧ poloidalPeriod (Wfield s B) R Z 0 ≠ 0 ∧
    ∃ R' Z' : ℝ → ℝ → ℝ,
      IotaOnTorus B R' Z'
        (h - ε * (toroidalPeriod (Wfield s B) R Z 0 / poloidalPeriod (Wfield s B) R Z 0)) ∧
      (∀ θ φ, ∃ u, R' θ φ = R u φ ∧ Z' θ φ = Z u φ) ∧
      (∀ u φ, ∃ θ, R u φ = R' θ φ ∧ Z u φ = Z' θ φ) := by
  have hRc : Continuous fun p : ℝ × ℝ => R p.1 p.2 := hT.contDiff_R.continuous
  have hZc : Continuous fun p : ℝ × ℝ => Z p.1 p.2 := hT.contDiff_z.continuous
  set g : ℝ × ℝ → ℂ := fun p => (⟨R p.1 p.2 - R₀ p.2, Z p.1 p.2 - Z₀ p.2⟩ : ℂ) with hgdef
  have hg_eq : g = fun p => ((R p.1 p.2 - R₀ p.2 : ℝ) : ℂ) + ((Z p.1 p.2 - Z₀ p.2 : ℝ) : ℂ) * I :=
    funext fun p => Complex.ext (by simp [hgdef]) (by simp [hgdef])
  have hgc : Continuous g := by
    rw [hg_eq]
    exact (Complex.continuous_ofReal.comp (hRc.sub (hR₀.comp continuous_snd))).add
      ((Complex.continuous_ofReal.comp (hZc.sub (hZ₀.comp continuous_snd))).mul
        continuous_const)
  have hper : ∀ φ, Function.Periodic (fun u => (⟨R u φ, Z u φ⟩ : ℂ)) (2 * π) := fun φ u => by
    simp only [hT.per_θ_R, hT.per_θ_z]
  have hg0 : ∀ p, g p ≠ 0 := by
    rintro ⟨u, φ⟩ h0
    obtain ⟨u', hu', heq⟩ := (hper φ).exists_mem_Ico₀ (by positivity) u
    apply hout φ
    refine ⟨u', Ico_subset_Icc_self hu', heq.symm.trans ?_⟩
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp only [hgdef, Complex.zero_re, Complex.zero_im] at h1 h2
    exact Complex.ext (by simp only; linarith) (by simp only; linarith)
  obtain ⟨Θ', hΘ'c, hΘ'⟩ := exists_angle_lift hgc hg0
  set Θ : ℝ → ℝ → ℝ := fun u φ => Θ' (u, φ) with hΘdef
  have hΘc : Continuous fun p : ℝ × ℝ => Θ p.1 p.2 := hΘ'c
  have hpolar : ∀ u φ, ∃ r, 0 < r ∧ R u φ - R₀ φ = r * Real.cos (Θ u φ) ∧
      Z u φ - Z₀ φ = r * Real.sin (Θ u φ) := fun u φ => by
    refine ⟨‖g (u, φ)‖, norm_pos_iff.mpr (hg0 _), ?_, ?_⟩
    · have := congrArg Complex.re (hΘ' (u, φ))
      rwa [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    · have := congrArg Complex.im (hΘ' (u, φ))
      rwa [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
  obtain ⟨ε, hε⟩ := exists_int_shift hΘ'c hg0 hΘ' (2 * π, 0) fun p => by
    simp only [hgdef, Prod.fst_add, Prod.snd_add, add_zero, hT.per_θ_R, hT.per_θ_z]
  obtain ⟨h, hh⟩ := exists_int_shift hΘ'c hg0 hΘ' (0, 2 * π) fun p => by
    simp only [hgdef, Prod.fst_add, Prod.snd_add, add_zero, hT.per_φ_R, hT.per_φ_z, hpR₀, hpZ₀]
  have hwθ : ∀ u φ, Θ (u + 2 * π) φ = Θ u φ + ε * (2 * π) := fun u φ => by
    have := hε (u, φ)
    simpa only [Prod.mk_add_mk, add_zero] using this
  have hwφ : ∀ u φ, Θ u (φ + 2 * π) = Θ u φ + h * (2 * π) := fun u φ => by
    have := hh (u, φ)
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using this
  -- `ε = ±1` from the Jordan index theorem on the section `φ = 0`
  have hγ : ContDiff ℝ 1 (fun u => (⟨R u 0, Z u 0⟩ : ℂ)) := by
    have he : (fun u => (⟨R u 0, Z u 0⟩ : ℂ)) =
        fun u => ((R u 0 : ℝ) : ℂ) + ((Z u 0 : ℝ) : ℂ) * I :=
      funext fun u => Complex.ext (by simp) (by simp)
    have hR1 : ContDiff ℝ 1 fun u => R u 0 :=
      (hT.contDiff_R.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    have hZ1 : ContDiff ℝ 1 fun u => Z u 0 :=
      (hT.contDiff_z.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    rw [he]
    exact (Complex.ofRealCLM.contDiff.comp hR1).add
      ((Complex.ofRealCLM.contDiff.comp hZ1).mul contDiff_const)
  have hsign := lift_sub_eq_of_simple (θ := fun u => Θ u 0) hγ (by simpa using hper 0 0)
    (hsimple 0) (hout 0) (hbdd 0) (hΘ'c.comp (continuous_id.prodMk continuous_const))
    fun t => by
      have := hΘ' (t, 0)
      have hgt : (⟨R t 0, Z t 0⟩ : ℂ) - ⟨R₀ 0, Z₀ 0⟩ = g (t, 0) :=
        Complex.ext (by simp [hgdef]) (by simp [hgdef])
      rw [hgt]
      exact this
  have hw0 := hwθ 0 0
  rw [zero_add] at hw0
  rw [hw0, add_sub_cancel_left] at hsign
  have hε1 : ε = 1 ∨ ε = -1 := by
    have h2π : (2 * π : ℝ) ≠ 0 := by positivity
    rcases hsign with h1 | h1
    · left
      have : (ε : ℝ) = 1 := mul_right_cancel₀ h2π (by rw [h1, one_mul])
      exact_mod_cast this
    · right
      have : (ε : ℝ) = -1 := mul_right_cancel₀ h2π (by rw [h1, neg_one_mul])
      exact_mod_cast this
  exact ⟨ε, h, hε1, fieldTorus_of_regular_level_winding hε1 hT hpos himm hUo hKU hB hdiv hs hBs
    hsK hds hφ hR₀ hZ₀ hpR₀ hpZ₀ hΘc hpolar hwθ hwφ⟩

end PlasmaLean.Forms
