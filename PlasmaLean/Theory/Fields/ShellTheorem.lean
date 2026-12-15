/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.Maxwell
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Newton's shell theorem (paper, Example [loop], thick coil)

Source: the paper's Example [loop] (thick circular coil): "Outside the coil, `G(x − y)` is
harmonic in `y` on each ball of radius `h` about `γ(t)`. The mean value property on concentric
spheres and interchange of integrals give `A(x) = I ∫ G(x − γ(t)) γ'(t) dt`."

Mathlib has no mean value property for harmonic functions in three dimensions. We prove the
needed instance directly: for a nonnegative radial density `f(|z|)` vanishing for `|z| ≥ h`,

  `∫ f(|z|) / |w − z| dz = |w|⁻¹ ∫ f(|z|) dz`   whenever `|w| > h`

(`shell_theorem`). The proof is in spherical coordinates, built from two planar polar changes
of variables (`lintegral_zonal`): the angular integral is
`∫₀^π sin α / √(r² + L² − 2Lr cos α) dα = 2 / L` for `r < L`. A reflection moves `w` to the
axis.
-/

open scoped RealInnerProductSpace ENNReal
open Set MeasureTheory Filter Real

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.Shell

open PlasmaLean.Fields

/-! ## Cylindrical splitting of space -/

/-- The coordinate map `z ↦ (z₂, (z₀, z₁))`. -/
def split (z : Space) : ℝ × (ℝ × ℝ) := (z 2, (z 0, z 1))

theorem measurePreserving_split : MeasurePreserving split volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_finTwoArrow ℝ)
  have h := h3.comp (h2.comp h1)
  convert h using 1
  funext z
  rfl

theorem norm_sq_eq (z : Space) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-! ## Spherical coordinates from two polar changes -/

theorem lintegral_polar_radial (k : ℝ → ℝ≥0∞) (hk : Measurable k) :
    ∫⁻ p : ℝ × ℝ, k (p.1 ^ 2 + p.2 ^ 2) =
      ENNReal.ofReal (2 * π) * ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * k (ρ ^ 2) := by
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  simp only [polarCoord_symm_apply, smul_eq_mul]
  have hρ : ∀ ρ θ : ℝ, (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = ρ ^ 2 := fun ρ θ => by
    linear_combination ρ ^ 2 * cos_sq_add_sin_sq θ
  simp only [hρ, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo]
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun ρ => ?_
  rw [show π - -π = 2 * π by ring]
  ring

theorem norm_eq_split (z : Space) : ‖z‖ = √((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) := by
  rw [← norm_sq_eq, Real.sqrt_sq (norm_nonneg z)]

/-- **Zonal integrals in spherical coordinates.** For a function of `|z|` and `z₂`,
`∫ Ψ(|z|, z₂) dz = 2π ∫_{r > 0} ∫_{0 < α < π} r² sin α Ψ(r, r cos α)`. -/
theorem lintegral_zonal (Ψ : ℝ → ℝ → ℝ≥0∞) (hΨ : Measurable (Function.uncurry Ψ)) :
    ∫⁻ z : Space, Ψ ‖z‖ (z 2) = ENNReal.ofReal (2 * π) *
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo 0 π, ENNReal.ofReal (p.1 ^ 2 * sin p.2) *
        Ψ p.1 (p.1 * cos p.2) := by
  have hΨ' : ∀ {α : Type} [MeasurableSpace α] {u v : α → ℝ}, Measurable u → Measurable v →
      Measurable fun a => Ψ (u a) (v a) := fun hu hv => hΨ.comp (hu.prodMk hv)
  set g : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q => Ψ (√(q.2.1 ^ 2 + q.2.2 ^ 2 + q.1 ^ 2)) q.1 with hg
  have hgm : Measurable g := hΨ' (by fun_prop) (by fun_prop)
  have h1 : ∫⁻ z : Space, Ψ ‖z‖ (z 2) = ∫⁻ q, g q := by
    rw [← measurePreserving_split.lintegral_comp hgm]
    refine lintegral_congr fun z => ?_
    simp only [hg, split, norm_eq_split]
  rw [h1, Measure.volume_eq_prod, lintegral_prod _ hgm.aemeasurable]
  have h2 : ∀ s : ℝ, ∫⁻ p : ℝ × ℝ, g (s, p) = ENNReal.ofReal (2 * π) *
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * Ψ (√(ρ ^ 2 + s ^ 2)) s := fun s => by
    have := lintegral_polar_radial (fun u => Ψ (√(u + s ^ 2)) s) (hΨ' (by fun_prop) (by fun_prop))
    simpa only [hg] using this
  simp only [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => {q : ℝ × ℝ | 0 < q.2}.indicator
    (fun q => ENNReal.ofReal q.2 * Ψ (√(q.2 ^ 2 + q.1 ^ 2)) q.1) q with hF
  have hFm : Measurable F :=
    Measurable.indicator
      ((ENNReal.measurable_ofReal.comp measurable_snd).mul (hΨ' (by fun_prop) (by fun_prop)))
      (measurableSet_lt measurable_const measurable_snd)
  have h3 : ∫⁻ s, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * Ψ (√(ρ ^ 2 + s ^ 2)) s =
      ∫⁻ q, F q := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hFm.aemeasurable]
    refine lintegral_congr fun s => ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun ρ => ?_
    simp only [hF, indicator, mem_Ioi, mem_ofPred_eq]
  rw [h3, ← lintegral_comp_polarCoord_symm, polarCoord_target]
  have hSm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo 0 π) := measurableSet_Ioi.prod measurableSet_Ioo
  have hS : Ioi (0 : ℝ) ×ˢ Ioo 0 π ⊆ Ioi 0 ×ˢ Ioo (-π) π :=
    prod_mono le_rfl (Ioo_subset_Ioo (by linarith [pi_pos]) le_rfl)
  rw [← inter_eq_left.mpr hS, ← Measure.restrict_restrict hSm, ← lintegral_indicator hSm]
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  obtain ⟨r, α⟩ := p
  obtain ⟨hr, hα⟩ := hp
  simp only [mem_Ioi] at hr
  simp only [polarCoord_symm_apply, smul_eq_mul, hF, indicator, mem_ofPred_eq, mem_prod,
    mem_Ioi, mem_Ioo]
  have hsq : √((r * sin α) ^ 2 + (r * cos α) ^ 2) = r := by
    rw [show (r * sin α) ^ 2 + (r * cos α) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * sin_sq_add_cos_sq α, Real.sqrt_sq hr.le]
  by_cases hpos : 0 < α
  · have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi hpos hα.2
    rw [ite_eq_left (mul_pos hr hs), ite_eq_left ⟨hr, hpos, hα.2⟩, hsq, ← mul_assoc,
      ← ENNReal.ofReal_mul hr.le]
    congr 2
    ring
  · have hs : sin α ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hpos) hα.1.le
    rw [ite_eq_right (by nlinarith), ite_eq_right (by tauto), mul_zero]

/-- The quadratic form `r² + L² - 2 L r cos α` under the square root of the kernel. -/
theorem quad_pos {r L : ℝ} (hr : 0 ≤ r) (hrL : r < L) (α : ℝ) :
    0 < r ^ 2 + L ^ 2 - 2 * L * (r * cos α) := by
  have hc : 0 ≤ 1 - cos α := by linarith [cos_le_one α]
  nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < L - r),
    mul_nonneg (mul_nonneg (hr.trans hrL.le) hr) hc]

/-- **The angular integral.** For `0 < r < L`,
`∫₀^π r² sin α (r² + L² - 2Lr cos α)^{-1/2} dα = 2 r² / L`. -/
theorem integral_angular {r L : ℝ} (hr : 0 < r) (hrL : r < L) :
    ∫ α in Ioo 0 π, r ^ 2 * sin α * (√(r ^ 2 + L ^ 2 - 2 * L * (r * cos α)))⁻¹ =
      2 * r ^ 2 / L := by
  have hL : 0 < L := hr.trans hrL
  have hQ := quad_pos hr.le hrL
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le]
  have hd : ∀ α ∈ uIcc 0 π, HasDerivAt (fun α => r / L * √(r ^ 2 + L ^ 2 - 2 * L * (r * cos α)))
      (r ^ 2 * sin α * (√(r ^ 2 + L ^ 2 - 2 * L * (r * cos α)))⁻¹) α := fun α _ => by
    have h1 : HasDerivAt (fun α => r ^ 2 + L ^ 2 - 2 * L * (r * cos α))
        (2 * L * r * sin α) α := by
      have := ((Real.hasDerivAt_cos α).const_mul r).const_mul (2 * L) |>.const_sub (r ^ 2 + L ^ 2)
      convert this using 1
      ring
    have h2 := (h1.sqrt (hQ α).ne').const_mul (r / L)
    convert h2 using 1
    have hs : 0 < √(r ^ 2 + L ^ 2 - 2 * L * (r * cos α)) := Real.sqrt_pos.mpr (hQ α)
    field_simp
  have hc : Continuous fun α => r ^ 2 * sin α * (√(r ^ 2 + L ^ 2 - 2 * L * (r * cos α)))⁻¹ :=
    (by fun_prop : Continuous fun α => r ^ 2 * sin α).mul
      ((by fun_prop : Continuous fun α => √(r ^ 2 + L ^ 2 - 2 * L * (r * cos α))).inv₀
        fun α => (Real.sqrt_pos.mpr (hQ α)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), cos_pi,
    cos_zero]
  rw [show r ^ 2 + L ^ 2 - 2 * L * (r * -1) = (L + r) ^ 2 by ring,
    show r ^ 2 + L ^ 2 - 2 * L * (r * 1) = (L - r) ^ 2 by ring,
    Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
  field_simp
  ring

/-- `∫₀^π r² sin α dα = 2 r²`. -/
theorem integral_sin_Ioo (r : ℝ) : ∫ α in Ioo 0 π, r ^ 2 * sin α = 2 * r ^ 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_const_mul, integral_sin, cos_pi, cos_zero]
  ring

theorem lintegral_angular {r L : ℝ} (hr : 0 < r) (hrL : r < L) :
    ∫⁻ α in Ioo 0 π, ENNReal.ofReal
      (r ^ 2 * sin α * (√(r ^ 2 + L ^ 2 - 2 * L * (r * cos α)))⁻¹) =
      ENNReal.ofReal (2 * r ^ 2 / L) := by
  have hQ := quad_pos hr.le hrL
  have hc : Continuous fun α => r ^ 2 * sin α * (√(r ^ 2 + L ^ 2 - 2 * L * (r * cos α)))⁻¹ :=
    (by fun_prop : Continuous fun α => r ^ 2 * sin α).mul
      ((by fun_prop : Continuous fun α => √(r ^ 2 + L ^ 2 - 2 * L * (r * cos α))).inv₀
        fun α => (Real.sqrt_pos.mpr (hQ α)).ne')
  rw [← integral_angular hr hrL, ofReal_integral_eq_lintegral_ofReal
    ((hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self)]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun α hα => ?_
  have := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have := Real.sqrt_pos.mpr (hQ α)
  positivity

theorem lintegral_sin {r : ℝ} :
    ∫⁻ α in Ioo 0 π, ENNReal.ofReal (r ^ 2 * sin α) = ENNReal.ofReal (2 * r ^ 2) := by
  rw [← integral_sin_Ioo r, ofReal_integral_eq_lintegral_ofReal
    ((by fun_prop : Continuous fun α => r ^ 2 * sin α).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun α hα => ?_
  have := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  positivity

/-- The kernel in zonal coordinates, `(r² + L² - 2Lc)^{-1/2}`. -/
noncomputable def kern (L r c : ℝ) : ℝ≥0∞ := ENNReal.ofReal (√(r ^ 2 + L ^ 2 - 2 * L * c))⁻¹

theorem measurable_kern (L : ℝ) : Measurable (Function.uncurry (kern L)) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

/-- One radius of the shell computation: the angular averages agree up to the factor `1/L`. -/
theorem radial_step (f : ℝ → ℝ≥0∞) {h L : ℝ} (hsupp : ∀ r, h ≤ r → f r = 0) (hL : h < L)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ α in Ioo 0 π, ENNReal.ofReal (r ^ 2 * sin α) * (f r * kern L r (r * cos α)) =
      ENNReal.ofReal L⁻¹ * ∫⁻ α in Ioo 0 π, ENNReal.ofReal (r ^ 2 * sin α) * f r := by
  by_cases hf : f r = 0
  · simp only [hf, zero_mul, mul_zero, lintegral_zero]
  have hrL : r < L := (not_le.mp fun h' => hf (hsupp r h')).trans hL
  have hQ := quad_pos hr.le hrL
  have e : ∀ α ∈ Ioo 0 π, ENNReal.ofReal (r ^ 2 * sin α) * (f r * kern L r (r * cos α)) =
      f r * ENNReal.ofReal (r ^ 2 * sin α * (√(r ^ 2 + L ^ 2 - 2 * L * (r * cos α)))⁻¹) :=
    fun α hα => by
      have := sin_pos_of_pos_of_lt_pi hα.1 hα.2
      rw [kern, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_const_mul _ (by fun_prop),
    lintegral_angular hr hrL, lintegral_mul_const _ (by fun_prop), lintegral_sin,
    div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
  ring

/-- **Newton's shell theorem, axial form.** If `f` vanishes from radius `h` on and `w` is the
point at height `L > h` on the axis, then `∫ f(|z|) / |w - z| dz = (1/L) ∫ f(|z|) dz`. -/
theorem lintegral_shell_axis (f : ℝ → ℝ≥0∞) (hf : Measurable f) {h L : ℝ}
    (hsupp : ∀ r, h ≤ r → f r = 0) (hL : h < L) (w : Space) (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hw2 : w 2 = L) :
    ∫⁻ z : Space, f ‖z‖ * ENNReal.ofReal ‖w - z‖⁻¹ =
      ENNReal.ofReal L⁻¹ * ∫⁻ z : Space, f ‖z‖ := by
  have hn : ∀ z : Space, ‖w - z‖ = √(‖z‖ ^ 2 + L ^ 2 - 2 * L * z 2) := fun z => by
    rw [norm_eq_split (w - z), norm_sq_eq]
    simp only [PiLp.sub_apply, hw0, hw1, hw2]
    ring_nf
  have h1 : ∫⁻ z : Space, f ‖z‖ * ENNReal.ofReal ‖w - z‖⁻¹ =
      ∫⁻ z : Space, (fun r c => f r * kern L r c) ‖z‖ (z 2) :=
    lintegral_congr fun z => by simp only [hn, kern]
  have h2 : ∫⁻ z : Space, f ‖z‖ = ∫⁻ z : Space, (fun r (_ : ℝ) => f r) ‖z‖ (z 2) := rfl
  have m1 : Measurable (Function.uncurry fun r c => f r * kern L r c) :=
    (hf.comp measurable_fst).mul (measurable_kern L)
  have m2 : Measurable (Function.uncurry fun r (_ : ℝ) => f r) := hf.comp measurable_fst
  have hs : Measurable fun p : ℝ × ℝ => p.1 ^ 2 * sin p.2 := by fun_prop
  set A : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1 ^ 2 * sin p.2) *
    (f p.1 * kern L p.1 (p.1 * cos p.2)) with hA
  set B : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1 ^ 2 * sin p.2) * f p.1 with hB
  have mA : Measurable A := (ENNReal.measurable_ofReal.comp hs).mul
    (m1.comp (measurable_fst.prodMk
      (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 * cos p.2)))
  have mB : Measurable B := (ENNReal.measurable_ofReal.comp hs).mul (hf.comp measurable_fst)
  rw [h1, h2, lintegral_zonal _ m1, lintegral_zonal _ m2, mul_left_comm]
  congr 1
  change ∫⁻ p in _, A p = _ * ∫⁻ p in _, B p
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ mA.aemeasurable,
    lintegral_prod _ mB.aemeasurable, ← lintegral_const_mul _ mB.lintegral_prod_right']
  exact setLIntegral_congr_fun measurableSet_Ioi fun r hr => radial_step f hsupp hL (r := r) hr

/-- **Newton's shell theorem.** If `f` vanishes from radius `h` on and `|x - c| > h`, then
`∫ f(|y - c|) / |x - y| dy = |x - c|⁻¹ ∫ f(|y - c|) dy`: outside its support, the Newtonian
potential of a radial density is that of its total mass placed at the centre. -/
theorem lintegral_shell (f : ℝ → ℝ≥0∞) (hf : Measurable f) {h : ℝ}
    (hsupp : ∀ r, h ≤ r → f r = 0) (c x : Space) (hx : h < ‖x - c‖) :
    ∫⁻ y : Space, f ‖y - c‖ * ENNReal.ofReal ‖x - y‖⁻¹ =
      ENNReal.ofReal ‖x - c‖⁻¹ * ∫⁻ y : Space, f ‖y - c‖ := by
  set v := x - c
  set L := ‖v‖
  set w : Space := EuclideanSpace.single 2 L
  have hw0 : w 0 = 0 := by simp [w]
  have hw1 : w 1 = 0 := by simp [w]
  have hw2 : w 2 = L := by simp [w]
  have hw : ‖w‖ = ‖v‖ := by
    rw [norm_eq_split, hw0, hw1, hw2, show (0 : ℝ) ^ 2 + 0 ^ 2 + L ^ 2 = L ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg v)]
  set T := Submodule.reflection (ℝ ∙ (w - v))ᗮ
  have hT : T w = v := Submodule.reflection_sub hw
  have e1 : ∫⁻ y : Space, f ‖y - c‖ * ENNReal.ofReal ‖x - y‖⁻¹ =
      ∫⁻ z : Space, f ‖z‖ * ENNReal.ofReal ‖v - z‖⁻¹ := by
    rw [← lintegral_add_right_eq_self _ c]
    refine lintegral_congr fun z => ?_
    simp only [v, add_sub_cancel_right, sub_add_eq_sub_sub, sub_right_comm x z c]
  have e2 : ∫⁻ y : Space, f ‖y - c‖ = ∫⁻ z : Space, f ‖z‖ := by
    rw [← lintegral_add_right_eq_self _ c]
    simp only [add_sub_cancel_right]
  have e3 : ∫⁻ z : Space, f ‖z‖ * ENNReal.ofReal ‖v - z‖⁻¹ =
      ∫⁻ z : Space, f ‖z‖ * ENNReal.ofReal ‖w - z‖⁻¹ := by
    rw [← (T.measurePreserving).lintegral_comp_emb T.toHomeomorph.measurableEmbedding]
    refine lintegral_congr fun z => ?_
    simp only [← hT, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [e1, e2, e3]
  exact lintegral_shell_axis f hf hsupp hx w hw0 hw1 hw2

/-- **Newton's shell theorem**, real form, for a nonnegative radial profile. No integrability
hypothesis is needed: both sides are computed from the same extended integral. -/
theorem integral_shell (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ r, 0 ≤ f r) {h : ℝ}
    (hsupp : ∀ r, h ≤ r → f r = 0) (c x : Space) (hx : h < ‖x - c‖) :
    ∫ y : Space, f ‖y - c‖ * ‖x - y‖⁻¹ = ‖x - c‖⁻¹ * ∫ y : Space, f ‖y - c‖ := by
  have m1 : Measurable fun y : Space => f ‖y - c‖ := hf.comp (by fun_prop)
  have m2 : Measurable fun y : Space => ‖x - y‖⁻¹ := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by have := hf0 ‖y - c‖; positivity)
      (show Measurable fun y : Space => f ‖y - c‖ * ‖x - y‖⁻¹ from
        m1.mul m2).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => hf0 _) m1.aestronglyMeasurable]
  have e : ∀ y : Space, ENNReal.ofReal (f ‖y - c‖ * ‖x - y‖⁻¹) =
      ENNReal.ofReal (f ‖y - c‖) * ENNReal.ofReal ‖x - y‖⁻¹ := fun y =>
    ENNReal.ofReal_mul (hf0 _)
  simp only [e]
  rw [lintegral_shell (fun r => ENNReal.ofReal (f r)) (ENNReal.measurable_ofReal.comp hf)
      (fun r hr => by simp only [hsupp r hr, ENNReal.ofReal_zero]) c x hx,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end PlasmaLean.Fields.Shell
