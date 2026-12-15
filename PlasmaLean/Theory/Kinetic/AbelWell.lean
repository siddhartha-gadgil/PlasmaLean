/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.MirrorSublevelInverse
public import PlasmaLean.Theory.Kinetic.WellIdentities
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The Abel transform of a well (Q-37(a), Q-37(b), N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(a) p. 3 and Q-37(b) Part I, p. 17,
assessed in N-220. Write `A f (h) = ∫_m^h f(t)/√(h − t) dt` (`A`).

* `action_eq_abel`: **layer cake**, `J = A L/√2` for the action and the sublevel length of any
  finite measured well with field strength at least `m`.
* `abel_abel`: `A (A f) (h) = π ∫_m^h f` (Tonelli and the beta kernel `beta_kernel`), so
  `A² L = π ∫ L`.
* `difference_integral`, `difference_hasDerivAt` (claim 33, necessary direction): for two
  wells with floor `m` and `d = J₁ − J₂`, `∫_m^h (L₁ − L₂) = (√2/π) A d (h)`, hence
  `L₁ − L₂ = (√2/π)(A d)′` wherever `L₁ − L₂` is continuous.
* `difference_formula`: if `d` vanishes on `(a, H)`, then on `(a, H)`
  `L₁ − L₂ = −(1/(√2π)) ∫_m^a d(t)(h − t)^{−3/2} dt` (`abel_of_vanish`, `hasDerivAt_tail`).
* `abel_hasDerivAt`: on `C¹` functions vanishing up to `m`, `(A g)′ = A g′` (`abel_shift`).
* `abel_inverse` (claim 33, converse half): for `d ∈ C¹` vanishing up to `m`,
  `K = (√2/π)(A d)′ = (√2/π) A d′` (`perturbation_eq_deriv`) satisfies `A K/√2 = d`.
* `floor_counterexample` (claim 8): **the observed heights must reach the floor.** Two finite
  measured wells with floor `m` with equal actions on `[a, H]` whose sublevel lengths differ at
  every height of `[a, H]`. The wells are explicit (`quadWell`):
  `L₁ = 4√(t − m)₊ + 4√(t − a)₊`, `L₂ = 8√(t − (m + a)/2)₊`, by `abel_half_root`
  (`A[√(· − α)₊](h) = π(h − α)/2`) and strict concavity of the root (`root_concave`). This
  replaces the source's smooth `L₁ = t − m + εK`; the converse half above is the general
  mechanism.

Not formalized: the real-analytic continuation of `L₁ − L₂` through `H` (claim 33). It needs
analyticity of the Abel transform in `h`, which Mathlib does not provide.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Real
open scoped Interval
open PlasmaLean.Kinetic.MirrorSublevelAction

namespace PlasmaLean.Kinetic.AbelWell

/-- The Abel transform `A f (h) = ∫_m^h f(t)/√(h − t) dt`. -/
def A (m : ℝ) (f : ℝ → ℝ) (h : ℝ) : ℝ := ∫ t in m..h, f t / √(h - t)

/-! ### Layer cake -/

section LayerCake

variable {X : Type*} [MeasurableSpace X]

theorem sublevelLength_mono (μ : Measure X) [IsFiniteMeasure μ] (B : X → ℝ) :
    Monotone (sublevelLength μ B) := fun _ _ hab =>
  measureReal_mono (fun x (hx : B x ≤ _) => le_trans hx hab) (measure_ne_top _ _)

/-- **Layer cake**: `J(h) = A L(h)/√2`. -/
theorem action_eq_abel (μ : Measure X) [IsFiniteMeasure μ] {B : X → ℝ} (hB : AEMeasurable B μ)
    {m h : ℝ} (floorB : ∀ᵐ x ∂μ, m ≤ B x) (hh : m ≤ h) :
    action μ B h = A m (sublevelLength μ B) h / √2 := by
  set M := √(2 * (h - m)) with hMdef
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hmono := sublevelLength_mono μ B
  let f : ℝ → ℝ := fun v => sublevelLength μ B (h - v ^ 2 / 2)
  have anti : AntitoneOn f (Icc 0 M) := fun x hx y _ hxy => hmono (by nlinarith [hx.1])
  have mono : MonotoneOn f (Icc (-M) 0) := fun x _ y hy hxy => hmono (by nlinarith [hy.2])
  have i1 : IntervalIntegrable f volume 0 M :=
    AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le hM])
  have i2 : IntervalIntegrable f volume (-M) 0 :=
    MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le (by linarith)])
  have heven : ∫ v in (-M)..0, f v = ∫ v in (0 : ℝ)..M, f v := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := M) f
    rw [neg_zero] at this
    rw [← this]
    simp only [f, neg_sq]
  have hfull := MirrorSublevelInverse.velocity_integral_eq_abel hmono hh
  rw [← intervalIntegral.integral_add_adjacent_intervals i2 i1, heven] at hfull
  rw [action_eq_integral_sublevel μ hB floorB, ← intervalIntegral.integral_of_le hM, A]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  change ∫ v in (0 : ℝ)..M, f v = _
  rw [eq_div_iff h2.ne']
  linear_combination (√2 / 2) * hfull +
    ((∫ u in m..h, sublevelLength μ B u / √(h - u)) / 2) * hs

end LayerCake

/-! ### `A² f = π ∫ f` -/

/-- The beta kernel is integrable. -/
theorem beta_kernel_integrableOn {t h : ℝ} (hth : t < h) :
    IntegrableOn (fun u => 1 / √((u - t) * (h - u))) (Ioo t h) := by
  have hi := intervalIntegral.intervalIntegrable_of_integral_ne_zero
    (by rw [WellIdentities.beta_kernel hth]; exact pi_ne_zero)
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hth.le).mp hi).mono_set
    Ioo_subset_Ioc_self

/-- `∫ (Ioo t h).indicator (c · kernel) = c π`. -/
private theorem kernel_indicator_integral {t h : ℝ} (hth : t < h) (c : ℝ) :
    ∫ u, (Ioo t h).indicator (fun u => c * (1 / √((u - t) * (h - u)))) u = c * π := by
  rw [integral_indicator measurableSet_Ioo, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hth.le,
    WellIdentities.beta_kernel hth]

/-- The integrand of `A (A f)` on the triangle `m < t < u < h`. -/
private def G (m h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  {p : ℝ × ℝ | m < p.2 ∧ p.2 < p.1 ∧ p.1 < h}.indicator
    (fun p => f p.2 * (1 / √((p.1 - p.2) * (h - p.1)))) p

private theorem G_section_u {m h : ℝ} (f : ℝ → ℝ) (t : ℝ) :
    (fun u => G m h f (u, t)) =
      if m < t then (Ioo t h).indicator (fun u => f t * (1 / √((u - t) * (h - u)))) else 0 := by
  funext u
  split_ifs with ht
  · simp only [G, indicator_apply, mem_ofPred_eq, mem_Ioo, ht, true_and]
  · simp only [G, indicator_apply, mem_ofPred_eq, ht, false_and, ite_false, Pi.zero_apply]

private theorem G_section_t {m h : ℝ} (f : ℝ → ℝ) (u : ℝ) :
    (fun t => G m h f (u, t)) =
      if u < h then (Ioo m u).indicator (fun t => f t * (1 / √((u - t) * (h - u)))) else 0 := by
  funext t
  split_ifs with hu
  · simp only [G, indicator_apply, mem_ofPred_eq, mem_Ioo, hu, and_true]
  · simp only [G, indicator_apply, mem_ofPred_eq, hu, and_false, ite_false, Pi.zero_apply]

private theorem G_measurable {m h : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (G m h f) := by
  refine Measurable.indicator (by fun_prop) ?_
  exact ((measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)))

private theorem G_integrable {m h : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f (Ioc m h)) : Integrable (G m h f) (volume.prod volume) := by
  rw [integrable_prod_iff' (G_measurable hf).aestronglyMeasurable]
  constructor
  · refine Eventually.of_forall fun t => ?_
    rw [G_section_u]
    split_ifs with ht
    · by_cases hth : t < h
      · exact IntegrableOn.integrable_indicator ((beta_kernel_integrableOn hth).const_mul (f t))
          measurableSet_Ioo
      · rw [Ioo_eq_empty (by linarith), indicator_empty]; exact integrable_zero _ _ _
    · exact integrable_zero _ _ _
  · have e : (fun t => ∫ u, ‖G m h f (u, t)‖) = (Ioo m h).indicator (fun t => |f t| * π) := by
      funext t
      have hn : (fun u => ‖G m h f (u, t)‖) = fun u => if m < t then (Ioo t h).indicator
          (fun u => |f t| * (1 / √((u - t) * (h - u)))) u else 0 := by
        funext u
        have := congrFun (G_section_u (m := m) (h := h) f t) u
        rw [this]
        split_ifs
        · simp only [indicator_apply]
          split_ifs
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a := 1 / √_) (by positivity)]
          · simp
        · simp
      rw [hn]
      by_cases ht : m < t
      · by_cases hth : t < h
        · simp only [ht, ite_true]
          rw [kernel_indicator_integral hth, indicator_of_mem (show _ ∈ Ioo _ _ from ⟨ht, hth⟩)]
        · simp only [ht, ite_true]
          rw [Ioo_eq_empty (by linarith),
            indicator_of_notMem (show _ ∉ Ioo _ _ from fun hx => hth hx.2)]
          simp
      · simp only [ht, ite_false, integral_zero]
        rw [indicator_of_notMem (show _ ∉ Ioo _ _ from fun hx => ht hx.1)]
    rw [e]
    exact IntegrableOn.integrable_indicator
      ((hfi.mono_set Ioo_subset_Ioc_self).abs.mul_const π) measurableSet_Ioo

/-- **`A² f = π ∫ f`** for measurable `f` integrable on `(m, h]`. -/
theorem abel_abel {m h : ℝ} (hmh : m ≤ h) {f : ℝ → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f (Ioc m h)) :
    A m (A m f) h = π * ∫ t in m..h, f t := by
  have hG := G_integrable hf hfi
  have swap := integral_integral_swap (f := fun u t => G m h f (u, t)) hG
  -- the `u`-outer side
  have lhs : ∫ u, ∫ t, G m h f (u, t) = A m (A m f) h := by
    have e : (fun u => ∫ t, G m h f (u, t)) =
        (Ioo m h).indicator (fun u => A m f u / √(h - u)) := by
      funext u
      rw [G_section_t]
      by_cases hu : u < h
      · simp only [hu, ite_true]
        by_cases hmu : m < u
        · rw [indicator_of_mem (show _ ∈ Ioo _ _ from ⟨hmu, hu⟩),
            integral_indicator measurableSet_Ioo,
            ← integral_Ioc_eq_integral_Ioo, A, intervalIntegral.integral_of_le hmu.le,
            ← integral_div]
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          have h1 : 0 ≤ u - t := by linarith [ht.2]
          rw [Real.sqrt_mul h1]
          field_simp
        · rw [Ioo_eq_empty (by linarith), indicator_empty, integral_zero,
            indicator_of_notMem (show _ ∉ Ioo _ _ from fun hx => hmu hx.1)]
      · simp only [hu, ite_false]
        rw [indicator_of_notMem (show _ ∉ Ioo _ _ from fun hx => hu hx.2)]
        exact integral_zero' _ _
    rw [e, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hmh]
    rfl
  -- the `t`-outer side
  have rhs : ∫ t, ∫ u, G m h f (u, t) = π * ∫ t in m..h, f t := by
    have e : (fun t => ∫ u, G m h f (u, t)) = (Ioo m h).indicator (fun t => f t * π) := by
      funext t
      rw [G_section_u]
      by_cases ht : m < t
      · simp only [ht, ite_true]
        by_cases hth : t < h
        · rw [kernel_indicator_integral hth, indicator_of_mem (show _ ∈ Ioo _ _ from ⟨ht, hth⟩)]
        · rw [Ioo_eq_empty (by linarith), indicator_empty, integral_zero,
            indicator_of_notMem (show _ ∉ Ioo _ _ from fun hx => hth hx.2)]
      · simp only [ht, ite_false]
        rw [indicator_of_notMem (show _ ∉ Ioo _ _ from fun hx => ht hx.1)]
        exact integral_zero' _ _
    rw [e, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      integral_mul_const, ← intervalIntegral.integral_of_le hmh, mul_comm]
  rw [← lhs, swap, rhs]

/-- **`A² L = π ∫ L`** for the sublevel length of a finite measured well. -/
theorem abel_abel_sublevel {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (B : X → ℝ) {m h : ℝ} (hmh : m ≤ h) :
    A m (A m (sublevelLength μ B)) h = π * ∫ t in m..h, sublevelLength μ B t := by
  have hmono := sublevelLength_mono μ B
  refine abel_abel hmh hmono.measurable ?_
  exact (hmono.monotoneOn _).integrableOn_isCompact isCompact_Icc |>.mono_set Ioc_subset_Icc_self

/-- A by-product of the Fubini argument: `A f/√(h − ·)` is integrable on `(m, h)`. -/
theorem abel_div_integrableOn {m h : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f (Ioc m h)) :
    IntegrableOn (fun u => A m f u / √(h - u)) (Ioo m h) := by
  have hG := (G_integrable hf hfi).integral_prod_left
  have e : (fun u => ∫ t, G m h f (u, t)) =
      (Ioo m h).indicator (fun u => A m f u / √(h - u)) := by
    funext u
    rw [G_section_t]
    by_cases hu : u < h
    · simp only [hu, ite_true]
      by_cases hmu : m < u
      · rw [indicator_of_mem (show _ ∈ Ioo _ _ from ⟨hmu, hu⟩),
            integral_indicator measurableSet_Ioo,
          ← integral_Ioc_eq_integral_Ioo, A, intervalIntegral.integral_of_le hmu.le,
          ← integral_div]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have h1 : 0 ≤ u - t := by linarith [ht.2]
        rw [Real.sqrt_mul h1]
        field_simp
      · rw [Ioo_eq_empty (by linarith), indicator_empty, integral_zero,
          indicator_of_notMem (show _ ∉ Ioo _ _ from fun hx => hmu hx.1)]
    · simp only [hu, ite_false]
      rw [indicator_of_notMem (show _ ∉ Ioo _ _ from fun hx => hu hx.2)]
      exact integral_zero' _ _
  rwa [e, integrable_indicator_iff measurableSet_Ioo] at hG

/-- `A f` is integrable on `(m, h)`. -/
theorem abel_integrableOn {m h : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f (Ioc m h)) : IntegrableOn (A m f) (Ioo m h) := by
  have hG := abel_div_integrableOn hf hfi
  have hb := hG.mul_bdd (g := fun u => √(h - u)) (c := √(h - m))
    (by fun_prop : Continuous fun u : ℝ => √(h - u)).aestronglyMeasurable
    (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun u hu => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith [hu.1]))
  refine hb.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun u hu => ?_
  have : 0 < √(h - u) := Real.sqrt_pos.mpr (by linarith [hu.2])
  field_simp
/-! ### The difference of two wells (claim 33, necessary direction) -/

section Difference

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem sublevel_integrableOn (μ : Measure X) [IsFiniteMeasure μ] (B : X → ℝ) (m h : ℝ) :
    IntegrableOn (sublevelLength μ B) (Ioc m h) :=
  ((sublevelLength_mono μ B).monotoneOn _).integrableOn_isCompact isCompact_Icc
    |>.mono_set Ioc_subset_Icc_self

/-- **Claim 33, integrated form.** For two finite measured wells with floor `m`, the difference
of actions `d = J₁ − J₂` determines the integrated difference of the sublevel lengths:
`∫_m^h (L₁ − L₂) = (√2/π) A d (h)`. -/
theorem difference_integral (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {B : X → ℝ} {C : Y → ℝ} (hB : AEMeasurable B μ)
    (hC : AEMeasurable C ν) {m h : ℝ} (floorB : ∀ᵐ x ∂μ, m ≤ B x)
    (floorC : ∀ᵐ y ∂ν, m ≤ C y) (hmh : m ≤ h) :
    ∫ t in m..h, (sublevelLength μ B t - sublevelLength ν C t) =
      √2 / π * A m (fun t => action μ B t - action ν C t) h := by
  have i1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hmh).mpr
    (abel_div_integrableOn (sublevelLength_mono μ B).measurable (sublevel_integrableOn μ B m h))
  have i2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hmh).mpr
    (abel_div_integrableOn (sublevelLength_mono ν C).measurable (sublevel_integrableOn ν C m h))
  have hA : A m (fun t => action μ B t - action ν C t) h =
      (A m (A m (sublevelLength μ B)) h - A m (A m (sublevelLength ν C)) h) / √2 := by
    change ∫ t in m..h, (action μ B t - action ν C t) / √(h - t) =
      ((∫ t in m..h, A m (sublevelLength μ B) t / √(h - t)) -
        ∫ t in m..h, A m (sublevelLength ν C) t / √(h - t)) / √2
    rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hmh] at ht
    rw [action_eq_abel μ hB floorB ht.1, action_eq_abel ν hC floorC ht.1]
    ring
  rw [hA, abel_abel_sublevel μ B hmh, abel_abel_sublevel ν C hmh,
    intervalIntegral.integral_sub (sublevelLength_mono μ B).intervalIntegrable
      (sublevelLength_mono ν C).intervalIntegrable]
  have h2 : √2 ≠ 0 := by positivity
  field_simp

/-- **Claim 33, differentiated form**: `L₁ − L₂ = (√2/π)(A d)′` at every height above the
floor where `L₁ − L₂` is continuous. -/
theorem difference_hasDerivAt (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {B : X → ℝ} {C : Y → ℝ} (hB : AEMeasurable B μ)
    (hC : AEMeasurable C ν) {m h : ℝ} (floorB : ∀ᵐ x ∂μ, m ≤ B x)
    (floorC : ∀ᵐ y ∂ν, m ≤ C y) (hmh : m < h)
    (hcont : ContinuousAt (fun t => sublevelLength μ B t - sublevelLength ν C t) h) :
    HasDerivAt (fun y => √2 / π * A m (fun t => action μ B t - action ν C t) y)
      (sublevelLength μ B h - sublevelLength ν C h) h := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((sublevelLength_mono μ B).intervalIntegrable.sub
      (sublevelLength_mono ν C).intervalIntegrable (a := m) (b := h))
    (((sublevelLength_mono μ B).measurable.sub
      (sublevelLength_mono ν C).measurable).stronglyMeasurable.stronglyMeasurableAtFilter)
    hcont
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hmh] with y hy
  exact (difference_integral μ ν hB hC floorB floorC hy.le).symm

end Difference

/-! ### The explicit form when the difference vanishes high up -/

/-- If `d` vanishes on `(a, y]`, then `A d (y) = ∫_m^a d(t)/√(y − t)`. -/
theorem abel_of_vanish {m a y : ℝ} (hma : m ≤ a) (hay : a < y) {d : ℝ → ℝ}
    (hd : IntervalIntegrable d volume m a) (hv : ∀ t ∈ Ioc a y, d t = 0) :
    A m d y = ∫ t in m..a, d t / √(y - t) := by
  have hg : ContinuousOn (fun t => 1 / √(y - t)) (uIcc m a) := by
    intro t ht
    rw [uIcc_of_le hma] at ht
    have : 0 < √(y - t) := Real.sqrt_pos.mpr (by linarith [ht.2])
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id).sqrt
      this.ne').continuousWithinAt
  have i1 : IntervalIntegrable (fun t => d t / √(y - t)) volume m a := by
    simpa only [mul_one_div] using hd.mul_continuousOn hg
  have hz : EqOn (fun t => d t / √(y - t)) 0 (Ioc a y) := fun t ht => by
    simp [hv t ht]
  have i2 : IntervalIntegrable (fun t => d t / √(y - t)) volume a y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hay.le).mpr
      ((integrableOn_zero).congr_fun hz.symm measurableSet_Ioc)
  rw [A, ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  rw [intervalIntegral.integral_of_le hay.le, setIntegral_congr_fun measurableSet_Ioc hz]
  simp

/-- Differentiating `∫_m^a d(t)/√(y − t)` in `y > a` under the integral sign. -/
theorem hasDerivAt_tail {m a h : ℝ} (hma : m ≤ a) (hah : a < h) {d : ℝ → ℝ}
    (hd : IntervalIntegrable d volume m a) :
    HasDerivAt (fun y => ∫ t in m..a, d t / √(y - t))
      (-(1 / 2) * ∫ t in m..a, d t * (h - t) ^ (-(3 / 2 : ℝ))) h := by
  set ε := (h - a) / 2 with hε
  have ε_pos : 0 < ε := by rw [hε]; linarith
  have hsep : ∀ t ∈ Ι m a, ∀ x ∈ Metric.ball h ε, ε ≤ x - t := by
    intro t ht x hx
    rw [uIoc_of_le hma] at ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    rw [hε] at hx ⊢
    linarith [ht.2]
  have hmeas : AEStronglyMeasurable d (volume.restrict (Ι m a)) := hd.def'.aestronglyMeasurable
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => d t * (x - t) ^ (-(1 / 2 : ℝ)))
    (F' := fun x t => d t * (1 * (-(1 / 2 : ℝ)) * (x - t) ^ (-(1 / 2 : ℝ) - 1)))
    (bound := fun t => ‖d t‖ * (1 / 2 * ε ^ (-(3 / 2 : ℝ))))
    (Metric.ball_mem_nhds h ε_pos)
    (Eventually.of_forall fun x => hmeas.mul (by fun_prop : Measurable fun t =>
      (x - t) ^ (-(1 / 2 : ℝ))).aestronglyMeasurable)
    (by
      refine hd.mul_continuousOn fun t ht => ?_
      rw [uIcc_of_le hma] at ht
      exact ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by change h - t ≠ 0; exact (by linarith [ht.2] : (0 : ℝ) < h - t).ne'))
        ).continuousWithinAt)
    (hmeas.mul (by fun_prop : Measurable fun t =>
      (1 * (-(1 / 2 : ℝ)) * (h - t) ^ (-(1 / 2 : ℝ) - 1))).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x hx => by
      have hxt := hsep t ht x hx
      rw [norm_mul, Real.norm_eq_abs (1 * _ * _), abs_mul, abs_of_nonneg
        (Real.rpow_nonneg (by linarith) _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      norm_num
      exact Real.rpow_le_rpow_of_nonpos ε_pos hxt (by norm_num))
    (hd.norm.mul_const _)
    (Eventually.of_forall fun t ht x hx => by
      have hxt := hsep t ht x hx
      exact (((hasDerivAt_id x).sub_const t).rpow_const
        (Or.inl (by simp only [id]; linarith))).const_mul (d t))
  have e1 : (fun y => ∫ t in m..a, d t / √(y - t)) =ᶠ[𝓝 h]
      fun y => ∫ t in m..a, d t * (y - t) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [lt_mem_nhds hah] with y hy
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hma] at ht
    rw [← MirrorSublevelInverse.kernel_eq_rpow (by linarith [ht.2]), mul_one_div]
  have e2 : ∫ t in m..a, d t * (1 * (-(1 / 2 : ℝ)) * (h - t) ^ (-(1 / 2 : ℝ) - 1)) =
      -(1 / 2) * ∫ t in m..a, d t * (h - t) ^ (-(3 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num]
    ring
  rw [← e2]
  exact key.2.congr_of_eventuallyEq e1

/-- **Claim 33, explicit formula.** If `d = J₁ − J₂` vanishes on `(a, H)` and `L₁ − L₂` is
continuous at `h ∈ (a, H)`, then
`L₁(h) − L₂(h) = −(1/(√2 π)) ∫_m^a d(t) (h − t)^{−3/2} dt`. -/
theorem difference_formula {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {B : X → ℝ} {C : Y → ℝ} (hB : AEMeasurable B μ)
    (hC : AEMeasurable C ν) {m a H h : ℝ} (floorB : ∀ᵐ x ∂μ, m ≤ B x)
    (floorC : ∀ᵐ y ∂ν, m ≤ C y) (hma : m < a) (hh : h ∈ Ioo a H)
    (hv : ∀ t ∈ Ioo a H, action μ B t = action ν C t)
    (hcont : ContinuousAt (fun t => sublevelLength μ B t - sublevelLength ν C t) h) :
    sublevelLength μ B h - sublevelLength ν C h =
      -(1 / (√2 * π)) * ∫ t in m..a, (action μ B t - action ν C t) * (h - t) ^ (-(3 / 2 : ℝ)) := by
  set d : ℝ → ℝ := fun t => action μ B t - action ν C t with hd
  have hdi : IntervalIntegrable d volume m a := by
    have j1 := abel_integrableOn (m := m) (h := a) (sublevelLength_mono μ B).measurable
      (sublevel_integrableOn μ B m a)
    have j2 := abel_integrableOn (m := m) (h := a) (sublevelLength_mono ν C).measurable
      (sublevel_integrableOn ν C m a)
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hma.le).mpr ?_
    refine IntegrableOn.congr_fun ((j1.div_const √2).sub (j2.div_const √2)) (fun t ht => ?_)
      measurableSet_Ioo
    simp only [Pi.sub_apply, d, action_eq_abel μ hB floorB ht.1.le,
      action_eq_abel ν hC floorC ht.1.le]
  have hderiv := difference_hasDerivAt μ ν hB hC floorB floorC (hma.trans hh.1) hcont
  have htail := (hasDerivAt_tail hma.le hh.1 hdi).const_mul (√2 / π)
  have heq : (fun y => √2 / π * A m d y) =ᶠ[𝓝 h]
      fun y => √2 / π * ∫ t in m..a, d t / √(y - t) := by
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with y hy
    rw [abel_of_vanish hma.le hy.1 hdi (fun t ht => by
      simp only [d, hv t ⟨ht.1, ht.2.trans_lt hy.2⟩, sub_self])]
  have := hderiv.unique (htail.congr_of_eventuallyEq heq)
  rw [this]
  have h2 : √2 ≠ 0 := by positivity
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (-∫ t in m..a, d t * (h - t) ^ (-(3 / 2 : ℝ))) * hs

/-! ### Half-root profiles and the floor counterexample (claim 8) -/

theorem half_root_integrable {α h : ℝ} (m : ℝ) (hmh : m ≤ h) :
    IntervalIntegrable (fun t => √(t - α) / √(h - t)) volume m h := by
  simpa only [mul_one_div] using
    (MirrorSublevelInverse.kernel_intervalIntegrable (h := h) hmh le_rfl).continuousOn_mul
      (g := fun t => √(t - α)) (by fun_prop)

/-- `∫_α^h √(t − α)/√(h − t) dt = π (h − α)/2`, by reflection and the beta kernel. -/
theorem half_root_beta {α h : ℝ} (hαh : α ≤ h) :
    ∫ t in α..h, √(t - α) / √(h - t) = π * (h - α) / 2 := by
  rcases hαh.eq_or_lt with rfl | hlt
  · simp
  have hI := half_root_integrable (α := α) α hαh
  have hrefl : (fun x => √(α + h - x - α) / √(h - (α + h - x))) =
      fun t => √(h - t) / √(t - α) := by
    funext x
    rw [show α + h - x - α = h - x by ring, show h - (α + h - x) = x - α by ring]
  have hJ : IntervalIntegrable (fun t => √(h - t) / √(t - α)) volume α h := by
    have := (hI.comp_sub_left (α + h)).symm
    rwa [show α + h - h = α by ring, show α + h - α = h by ring, hrefl] at this
  have hJI : ∫ t in α..h, √(h - t) / √(t - α) = ∫ t in α..h, √(t - α) / √(h - t) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun t => √(t - α) / √(h - t)) (a := α) (b := h) (α + h)
    rw [show α + h - h = α by ring, show α + h - α = h by ring] at this
    rw [← this, hrefl]
  have key : EqOn (fun t => √(t - α) / √(h - t) + √(h - t) / √(t - α))
      (fun t => (h - α) * (1 / √((t - α) * (h - t)))) (uIcc α h) := by
    intro t ht
    rw [uIcc_of_le hαh] at ht
    beta_reduce
    rw [Real.sqrt_mul (by linarith [ht.1])]
    have hp := Real.sq_sqrt (show 0 ≤ t - α by linarith [ht.1])
    have hq := Real.sq_sqrt (show 0 ≤ h - t by linarith [ht.2])
    rcases eq_or_ne (√(t - α)) 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne (√(h - t)) 0 with h1 | h1
    · simp [h1]
    field_simp
    linarith
  have hsum := intervalIntegral.integral_congr (μ := volume) key
  rw [intervalIntegral.integral_add hI hJ, hJI, intervalIntegral.integral_const_mul,
    WellIdentities.beta_kernel hlt] at hsum
  linarith

/-- `A [√(· − α)₊] (h) = π (h − α)/2` for `m ≤ α ≤ h`. -/
theorem abel_half_root {m α h : ℝ} (hmα : m ≤ α) (hαh : α ≤ h) :
    A m (fun t => √(t - α)) h = π * (h - α) / 2 := by
  have hmh := hmα.trans hαh
  have hI := half_root_integrable (α := α) m hmh
  have s1 : uIcc m α ⊆ uIcc m h := by
    rw [uIcc_of_le hmα, uIcc_of_le hmh]; exact Icc_subset_Icc le_rfl hαh
  have s2 : uIcc α h ⊆ uIcc m h := by
    rw [uIcc_of_le hαh, uIcc_of_le hmh]; exact Icc_subset_Icc hmα le_rfl
  have hz : ∫ t in m..α, √(t - α) / √(h - t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    rw [uIcc_of_le hmα] at ht
    simp [Real.sqrt_eq_zero'.mpr (show t - α ≤ 0 by linarith [ht.2])]
  change ∫ t in m..h, √(t - α) / √(h - t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI.mono_set s1) (hI.mono_set s2), hz,
    zero_add, half_root_beta hαh]

theorem abel_two_half_roots {m α β h : ℝ} (hα : m ≤ α) (hβ : m ≤ β) (hαh : α ≤ h)
    (hβh : β ≤ h) :
    A m (fun t => 4 * √(t - α) + 4 * √(t - β)) h = 2 * π * (h - α) + 2 * π * (h - β) := by
  have hmh : m ≤ h := hα.trans hαh
  have e := abel_half_root hα hαh
  have f := abel_half_root hβ hβh
  simp only [A] at e f ⊢
  rw [intervalIntegral.integral_congr (g := fun t => 4 * (√(t - α) / √(h - t)) +
      4 * (√(t - β) / √(h - t))) (fun t _ => by beta_reduce; ring),
    intervalIntegral.integral_add ((half_root_integrable (α := α) m hmh).const_mul 4)
      ((half_root_integrable (α := β) m hmh).const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e, f]
  ring

/-- The quadratic well of floor `α`: length on `[-R, R]` pushed forward by `x ↦ α + x²/4`,
observed through the identity field. -/
def quadWell (R α : ℝ) : Measure ℝ := (volume.restrict (Icc (-R) R)).map (fun x => α + x ^ 2 / 4)

instance (R α : ℝ) : IsFiniteMeasure (quadWell R α) := by
  unfold quadWell; infer_instance

theorem quadWell_floor {R α m : ℝ} (hmα : m ≤ α) : ∀ᵐ x ∂quadWell R α, m ≤ id x := by
  unfold quadWell
  rw [ae_map_iff (by fun_prop : Measurable fun x : ℝ => α + x ^ 2 / 4).aemeasurable
    (measurableSet_le measurable_const measurable_id)]
  exact Eventually.of_forall fun x => by
    simp only [id]; nlinarith [sq_nonneg x]

theorem quadWell_sublevel {R α t : ℝ} (hR : 0 ≤ R) (ht : t ≤ α + R ^ 2 / 4) :
    sublevelLength (quadWell R α) id t = 4 * √(t - α) := by
  unfold sublevelLength quadWell
  change ((volume.restrict (Icc (-R) R)).map (fun x => α + x ^ 2 / 4)).real (Iic t) = _
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop))]
  rcases lt_or_ge t α with hlt | hge
  · have : (fun x : ℝ => α + x ^ 2 / 4) ⁻¹' Iic t ∩ Icc (-R) R = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro hx
      nlinarith [sq_nonneg x]
    rw [this, measure_empty, ENNReal.toReal_zero, Real.sqrt_eq_zero'.mpr (by linarith),
      mul_zero]
  · set s := √(t - α) with hs
    have hs2 : s ^ 2 = t - α := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsR : 2 * s ≤ R := by nlinarith
    have : (fun x : ℝ => α + x ^ 2 / 4) ⁻¹' Iic t ∩ Icc (-R) R = Icc (-(2 * s)) (2 * s) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨hx, -⟩
        exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity)
      · rintro ⟨h1, h2⟩
        refine ⟨?_, by linarith, by linarith⟩
        have := sq_le_sq' h1 h2
        nlinarith
    rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring

/-- Strict concavity of the square root at a midpoint. -/
theorem root_concave {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    √x + √y < 2 * √((x + y) / 2) := by
  have hp := Real.sq_sqrt hx
  have hq := Real.sq_sqrt hy
  have hr := Real.sq_sqrt (show 0 ≤ (x + y) / 2 by linarith)
  have hne : √x - √y ≠ 0 := fun h => hxy (by rw [← hp, ← hq, sub_eq_zero.mp h])
  have hpos : 0 < (√x - √y) ^ 2 := by positivity
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  nlinarith

/-- **Claim 8: the observed heights must reach the floor.** For `m < a ≤ H` there are two
finite measured wells with floor `m` (observed through the identity field) whose actions agree at
every height of `[a, H]` but whose sublevel lengths differ at every height of `[a, H]`.
Explicitly `L₁ = 4√(t − m)₊ + 4√(t − a)₊` and `L₂ = 8√(t − c)₊` with `c = (m + a)/2`. -/
theorem floor_counterexample {m a H : ℝ} (hma : m < a) (haH : a ≤ H) :
    ∃ μ₁ μ₂ : Measure ℝ, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      (∀ᵐ x ∂μ₁, m ≤ id x) ∧ (∀ᵐ x ∂μ₂, m ≤ id x) ∧
      (∀ h ∈ Icc a H, action μ₁ id h = action μ₂ id h) ∧
      ∀ h ∈ Icc a H, sublevelLength μ₁ id h < sublevelLength μ₂ id h := by
  set R := 2 * √(H - m) with hRdef
  set c := (m + a) / 2 with hc
  have hR : 0 ≤ R := by positivity
  have hR2 : R ^ 2 / 4 = H - m := by
    rw [hRdef, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hmc : m ≤ c := by rw [hc]; linarith
  have f1 : ∀ᵐ x ∂(quadWell R m + quadWell R a), m ≤ id x :=
    ae_add_measure_iff.mpr ⟨quadWell_floor le_rfl, quadWell_floor hma.le⟩
  have f2 : ∀ᵐ x ∂(quadWell R c + quadWell R c), m ≤ id x :=
    ae_add_measure_iff.mpr ⟨quadWell_floor hmc, quadWell_floor hmc⟩
  have L1 : ∀ t ≤ H, sublevelLength (quadWell R m + quadWell R a) id t =
      4 * √(t - m) + 4 * √(t - a) := fun t ht => by
    unfold sublevelLength
    rw [measureReal_add_apply]
    exact congrArg₂ (· + ·) (quadWell_sublevel hR (by linarith))
      (quadWell_sublevel hR (by linarith))
  have L2 : ∀ t ≤ H, sublevelLength (quadWell R c + quadWell R c) id t =
      4 * √(t - c) + 4 * √(t - c) := fun t ht => by
    unfold sublevelLength
    rw [measureReal_add_apply]
    exact congrArg₂ (· + ·) (quadWell_sublevel hR (by linarith))
      (quadWell_sublevel hR (by linarith))
  refine ⟨_, _, inferInstance, inferInstance, f1, f2, fun h hh => ?_, fun h hh => ?_⟩
  · have hmh : m ≤ h := by linarith [hh.1]
    rw [action_eq_abel _ measurable_id.aemeasurable f1 hmh,
      action_eq_abel _ measurable_id.aemeasurable f2 hmh]
    congr 1
    have c1 : A m (sublevelLength (quadWell R m + quadWell R a) id) h =
        A m (fun t => 4 * √(t - m) + 4 * √(t - a)) h :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hmh] at ht
        beta_reduce
        rw [L1 t (by linarith [ht.2, hh.2])]
    have c2 : A m (sublevelLength (quadWell R c + quadWell R c) id) h =
        A m (fun t => 4 * √(t - c) + 4 * √(t - c)) h :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hmh] at ht
        beta_reduce
        rw [L2 t (by linarith [ht.2, hh.2])]
    have hch : c ≤ h := by rw [hc]; linarith [hh.1]
    rw [c1, c2, abel_two_half_roots le_rfl hma.le hmh hh.1,
      abel_two_half_roots hmc hmc hch hch, hc]
    ring
  · rw [L1 h hh.2, L2 h hh.2]
    have hx : 0 ≤ h - m := by linarith [hh.1]
    have hy : 0 ≤ h - a := by linarith [hh.1]
    have := root_concave hx hy (by linarith)
    rw [show (h - m + (h - a)) / 2 = h - c by rw [hc]; ring] at this
    linarith

/-! ### Differentiation under `A` and the converse half of claim 33 -/

private theorem zero_piece {f : ℝ → ℝ} {a b : ℝ} (hz : ∀ t ∈ uIcc a b, f t = 0) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = 0 := by
  constructor
  · rw [intervalIntegrable_iff]
    exact integrableOn_zero.congr_fun (fun t ht => (hz t (uIoc_subset_uIcc ht)).symm)
      measurableSet_uIoc
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) hz]
    simp

/-- On functions vanishing up to `m`, `A` is a convolution on a fixed interval:
`A g (x) = ∫_0^R g(x − s) s^{−1/2} ds` whenever `x − m ≤ R`. -/
theorem abel_shift {m : ℝ} {g : ℝ → ℝ} (hgc : Continuous g) (hg0 : ∀ t ≤ m, g t = 0)
    {x R : ℝ} (hR : x - m ≤ R) (hR0 : 0 ≤ R) :
    A m g x = ∫ s in (0 : ℝ)..R, g (x - s) * s ^ (-(1 / 2 : ℝ)) := by
  set f : ℝ → ℝ := fun t => g t / √(x - t) with hf
  have hsub := intervalIntegral.integral_comp_sub_left f (a := 0) (b := R) x
  rw [sub_zero] at hsub
  have hc : ∫ s in (0 : ℝ)..R, g (x - s) * s ^ (-(1 / 2 : ℝ)) =
      ∫ s in (0 : ℝ)..R, f (x - s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hR0] at hs
    simp only [hf, sub_sub_cancel, Real.sqrt_eq_rpow, Real.rpow_neg hs.1, div_eq_mul_inv]
  rw [hc, hsub]
  have z1 := zero_piece (f := f) (a := x - R) (b := m) fun t ht => by
    rw [uIcc_of_le (by linarith)] at ht
    simp only [hf, hg0 t ht.2, zero_div]
  have i2 : IntervalIntegrable f volume m x := by
    rcases le_or_gt m x with hmx | hxm
    · simpa only [hf, mul_one_div] using
        (MirrorSublevelInverse.kernel_intervalIntegrable (h := x) hmx le_rfl).continuousOn_mul
          hgc.continuousOn
    · exact (zero_piece fun t ht => by
        rw [uIcc_of_ge hxm.le] at ht
        simp only [hf, hg0 t ht.2, zero_div]).1
  rw [← intervalIntegral.integral_add_adjacent_intervals z1.1 i2, z1.2, zero_add]
  rfl

/-- A `C¹` function vanishing up to `m` has derivative vanishing up to `m`. -/
theorem deriv_vanish {m : ℝ} {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg'c : Continuous g') (hg0 : ∀ t ≤ m, g t = 0) : ∀ t ≤ m, g' t = 0 := by
  have hlt : Iio m ⊆ {t | g' t = 0} := fun t (ht : t < m) => by
    have h0 : HasDerivAt g 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds ht] with y hy using hg0 y hy.le)
    exact (hg t).unique h0
  have hcl := (isClosed_eq hg'c continuous_const).closure_subset_iff.mpr hlt
  rw [closure_Iio] at hcl
  exact fun t ht => hcl ht

/-- **Differentiation commutes with `A`** on `C¹` functions vanishing up to `m`:
`(A g)′ = A g′`. -/
theorem abel_hasDerivAt {m : ℝ} {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg'c : Continuous g') (hg0 : ∀ t ≤ m, g t = 0) (y : ℝ) :
    HasDerivAt (A m g) (A m g' y) y := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hg'0 := deriv_vanish hg hg'c hg0
  set R := |y - m| + 1 with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hRy : ∀ x ∈ Metric.ball y 1, x - m ≤ R := fun x hx => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    rw [hRdef]; linarith [le_abs_self (y - m)]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := y - 1 - R) (b := y + 1)).exists_bound_of_continuousOn
    hg'c.continuousOn
  have hker : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hF0 : IntervalIntegrable (fun s => g (y - s) * s ^ (-(1 / 2 : ℝ))) volume 0 R :=
    hker.continuousOn_mul (g := fun s => g (y - s)) (by fun_prop)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s => g (x - s) * s ^ (-(1 / 2 : ℝ)))
    (F' := fun x s => g' (x - s) * s ^ (-(1 / 2 : ℝ)))
    (bound := fun s => M * s ^ (-(1 / 2 : ℝ))) (a := 0) (b := R) (x₀ := y)
    (Metric.ball_mem_nhds y one_pos)
    (Eventually.of_forall fun x =>
      ((hgc.measurable.comp (measurable_const.sub measurable_id)).mul
        (measurable_id.pow_const _)).aestronglyMeasurable)
    hF0
    ((hg'c.measurable.comp (measurable_const.sub measurable_id)).mul
        (measurable_id.pow_const _)).aestronglyMeasurable
    (Eventually.of_forall fun s hs x hx => by
      rw [uIoc_of_le hR0] at hs
      have hx' := hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx'
      have hmem : x - s ∈ Icc (y - 1 - R) (y + 1) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      exact mul_le_mul_of_nonneg_right (hM _ hmem) (Real.rpow_nonneg hs.1.le _))
    (hker.const_mul M)
    (Eventually.of_forall fun s _ x _ =>
      ((hg (x - s)).comp_sub_const x s).mul_const _)
  refine (key.2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Metric.ball_mem_nhds y one_pos] with x hx
    exact abel_shift hgc hg0 (hRy x hx) hR0
  · exact (abel_shift hg'c hg'0 (hRy y (Metric.mem_ball_self one_pos)) hR0).symm

theorem abel_const_mul (m c : ℝ) (f : ℝ → ℝ) (h : ℝ) :
    A m (fun t => c * f t) h = c * A m f h := by
  simp only [A, mul_div_assoc, intervalIntegral.integral_const_mul]

/-- **Claim 33, converse half: every difference arises.** Let `d` be `C¹` and vanish up to
`m`, and put `K = (√2/π)(A d)′ = (√2/π) A d′`. Then `A K/√2 = d` at every height above the floor:
a perturbation `L₁ = L₂ + K` of the sublevel length changes the action by exactly `d`. -/
theorem abel_inverse {m : ℝ} {d d1 : ℝ → ℝ} (hd : ∀ x, HasDerivAt d (d1 x) x)
    (hd1c : Continuous d1) (hd0 : ∀ t ≤ m, d t = 0) {h : ℝ} (hmh : m ≤ h) :
    A m (fun t => √2 / π * A m d1 t) h / √2 = d h := by
  rw [abel_const_mul, abel_abel hmh hd1c.measurable
      (hd1c.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hd1c.intervalIntegrable _ _), hd0 m le_rfl, sub_zero]
  have h2 : √2 ≠ 0 := by positivity
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp

/-- The perturbation `K = (√2/π) A d′` of the converse half is the derivative of
`(√2/π) A d`. -/
theorem perturbation_eq_deriv {m : ℝ} {d d1 : ℝ → ℝ} (hd : ∀ x, HasDerivAt d (d1 x) x)
    (hd1c : Continuous d1) (hd0 : ∀ t ≤ m, d t = 0) (y : ℝ) :
    HasDerivAt (fun x => √2 / π * A m d x) (√2 / π * A m d1 y) y :=
  (abel_hasDerivAt hd hd1c hd0 y).const_mul _

/-! ### The smooth realisation of Part III, one-dimensional part (claim 38) -/

theorem abel_add {m h : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun t => f t / √(h - t)) volume m h)
    (hg : IntervalIntegrable (fun t => g t / √(h - t)) volume m h) :
    A m (fun t => f t + g t) h = A m f h + A m g h := by
  simp only [A, add_div]
  exact intervalIntegral.integral_add hf hg

/-- **The perturbed width has exactly the perturbed action.** If `L₀` has action
`A L₀/√2` and `K = (√2/π) A d′`, then the width `L₀ + c K` has action `A L₀/√2 + c d`. In
Part III, `c = ε (f(Pα) − f(α))`. -/
theorem perturbed_action {m h c : ℝ} (hmh : m ≤ h) {L₀ d d1 : ℝ → ℝ}
    (hL : IntervalIntegrable (fun t => L₀ t / √(h - t)) volume m h)
    (hd : ∀ x, HasDerivAt d (d1 x) x) (hd1c : Continuous d1) (hd0 : ∀ t ≤ m, d t = 0) :
    A m (fun t => L₀ t + c * (√2 / π * A m d1 t)) h / √2 = A m L₀ h / √2 + c * d h := by
  have hK : IntervalIntegrable (fun t => A m d1 t / √(h - t)) volume m h :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hmh).mpr
      (abel_div_integrableOn hd1c.measurable (hd1c.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
  have hcK : IntervalIntegrable (fun t => c * (√2 / π * A m d1 t) / √(h - t)) volume m h := by
    simpa only [mul_div_assoc] using (hK.const_mul (√2 / π)).const_mul c
  rw [abel_add hL hcK, abel_const_mul m c, ← abel_inverse hd hd1c hd0 hmh]
  ring

/-- **The perturbation above the support of `d`** (Part III, claim 33). If `d` is `C¹` and
vanishes outside `(m, a)`, then for `h > a`,
`K(h) = (√2/π) A d′(h) = −(1/(√2 π)) ∫_m^a d(t) (h − t)^{−3/2} dt`. In particular `K(H) = 0`
exactly when `∫_m^a d(t)/(H − t)^{3/2} dt = 0`, the linear condition imposed in Part III. -/
theorem perturbation_formula {m a h : ℝ} (hma : m ≤ a) (hah : a < h) {d d1 : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt d (d1 x) x) (hd1c : Continuous d1) (hd0 : ∀ t ≤ m, d t = 0)
    (hda : ∀ t, a < t → d t = 0) :
    √2 / π * A m d1 h = -(1 / (√2 * π)) * ∫ t in m..a, d t * (h - t) ^ (-(3 / 2 : ℝ)) := by
  have hdc : Continuous d := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hdi : IntervalIntegrable d volume m a := hdc.intervalIntegrable _ _
  have h1 := abel_hasDerivAt hd hd1c hd0 h
  have h2 := hasDerivAt_tail hma hah hdi
  have heq : A m d =ᶠ[𝓝 h] fun y => ∫ t in m..a, d t / √(y - t) := by
    filter_upwards [lt_mem_nhds hah] with y hy
    exact abel_of_vanish hma hy hdi fun t ht => hda t ht.1
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [this]
  have h2' : √2 ≠ 0 := by positivity
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (-∫ t in m..a, d t * (h - t) ^ (-(3 / 2 : ℝ))) * hs

end PlasmaLean.Kinetic.AbelWell
