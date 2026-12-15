/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.MirrorSublevelAction
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Recovering sublevel lengths from the one-way action (Q-37 (a), N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(a), pp. 2–3, assessed in N-220.

Integrating the action over a second velocity coordinate turns the square root into the
ramp `P(h) = ∫ (h − B)₊ dμ` (`action_velocity_integral`): the cross-section is a semicircle of
squared radius `2(h − B)₊`. The right difference quotient of the ramp tends to the sublevel
length (`ramp_right_limit`). Hence equal actions on `(a, H)` give equal sublevel lengths at
**every** `a ≤ b < H` (`sublevels_eq_of_actions`), for different measure spaces, with plateaus
and atoms. The atom at the ceiling is invisible (`ceiling_counterexample`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Topology

namespace PlasmaLean.Kinetic.MirrorSublevelInverse

open MirrorSublevelAction

/-- Area of a half disc, on any symmetric interval containing its diameter. -/
theorem integral_sqrt_sub_sq {c M : ℝ} (hc : 0 ≤ c) (hcM : c ≤ M ^ 2) (hM : 0 ≤ M) :
    ∫ v in (-M)..M, √(c - v ^ 2) = π * c / 2 := by
  rcases hc.eq_or_lt with rfl | hc
  · have : ∀ v : ℝ, √(-v ^ 2) = 0 := fun v =>
      Real.sqrt_eq_zero'.mpr (by nlinarith [sq_nonneg v])
    simp [this]
  set r := √c with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hc
  have hrr : r ^ 2 = c := Real.sq_sqrt hc.le
  have hrM : r ≤ M := by
    rw [hr]; exact Real.sqrt_le_iff.mpr ⟨hM, by nlinarith⟩
  have zero_out : ∀ v, r ^ 2 ≤ v ^ 2 → √(c - v ^ 2) = 0 := fun v hv =>
    Real.sqrt_eq_zero'.mpr (by linarith)
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun v => √(c - v ^ 2)) volume a b :=
    fun a b => (by fun_prop : Continuous fun v : ℝ => √(c - v ^ 2)).intervalIntegrable a b
  have left : ∫ v in (-M)..(-r), √(c - v ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    intro v hv
    rw [uIcc_of_le (by linarith)] at hv
    exact zero_out v (by nlinarith [hv.1, hv.2])
  have right : ∫ v in r..M, √(c - v ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    intro v hv
    rw [uIcc_of_le hrM] at hv
    exact zero_out v (by nlinarith [hv.1, hv.2])
  have middle : ∫ v in (-r)..r, √(c - v ^ 2) = π * c / 2 := by
    have hs := intervalIntegral.integral_comp_mul_left (fun v => √(c - v ^ 2))
      (a := -1) (b := 1) hr0.ne'
    have hpt : ∀ u : ℝ, √(c - (r * u) ^ 2) = r * √(1 - u ^ 2) := by
      intro u
      rw [show c - (r * u) ^ 2 = r ^ 2 * (1 - u ^ 2) by rw [← hrr]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
    simp only [hpt, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq,
      mul_neg, mul_one, smul_eq_mul] at hs
    field_simp at hs
    rw [hrr] at hs
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint (-r) M),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-r) r) (hint r M),
    left, right, middle]
  ring

/-- The pointwise semicircle identity behind `action_velocity_integral`. -/
theorem semicircle {base h b : ℝ} (hb : base ≤ b) (hh : base ≤ h) :
    ∫ v in (-√(2 * (h - base)))..√(2 * (h - base)), √(2 * (h - v ^ 2 / 2 - b)) =
      π * max (h - b) 0 := by
  have hpt : ∀ v : ℝ, √(2 * (h - v ^ 2 / 2 - b)) = √(2 * max (h - b) 0 - v ^ 2) := by
    intro v
    rcases le_total 0 (h - b) with hpos | hneg
    · rw [max_eq_left hpos]; ring_nf
    · rw [max_eq_right hneg, Real.sqrt_eq_zero'.mpr (by nlinarith [sq_nonneg v]),
        Real.sqrt_eq_zero'.mpr (by nlinarith [sq_nonneg v])]
  simp only [hpt]
  rw [integral_sqrt_sub_sq (by positivity) _ (Real.sqrt_nonneg _)]
  · ring
  · rw [Real.sq_sqrt (by linarith)]
    have := max_le (show h - b ≤ h - base by linarith) (show (0 : ℝ) ≤ h - base by linarith)
    linarith

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The ramp `P(h) = ∫ (h − B)₊ dμ`, whose right derivative is the sublevel length. -/
def ramp (μ : Measure X) (B : X → ℝ) (h : ℝ) : ℝ := ∫ x, max (h - B x) 0 ∂μ

/-- Below the floor of the well the action vanishes. -/
theorem action_eq_zero_of_le (μ : Measure X) {B : X → ℝ} {base t : ℝ}
    (floor : ∀ᵐ x ∂μ, base ≤ B x) (ht : t ≤ base) : action μ B t = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [floor] with x hx
  exact Real.sqrt_eq_zero'.mpr (by linarith)

/-- **Velocity integral of the action** (`action_velocity_integral`): integrating the action
over a second velocity coordinate gives `π` times the ramp. Fubini applies since the measure is
finite and the speed bounded. -/
theorem action_velocity_integral (μ : Measure X) [IsFiniteMeasure μ] {B : X → ℝ}
    (hB : AEMeasurable B μ) {base h : ℝ} (floor : ∀ᵐ x ∂μ, base ≤ B x) (hh : base ≤ h) :
    ∫ v in (-√(2 * (h - base)))..√(2 * (h - base)), action μ B (h - v ^ 2 / 2) =
      π * ramp μ B h := by
  set M := √(2 * (h - base))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  let ν : Measure ℝ := volume.restrict (Ioc (-M) M)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let f : ℝ → X → ℝ := fun v x => √(2 * (h - v ^ 2 / 2 - B x))
  have hB2 : AEMeasurable (fun p : ℝ × X => B p.2) (ν.prod μ) :=
    hB.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hmeas : AEMeasurable (Function.uncurry f) (ν.prod μ) := by
    change AEMeasurable (fun p : ℝ × X => √(2 * (h - p.1 ^ 2 / 2 - B p.2))) _
    fun_prop
  have hfloor2 : ∀ᵐ p ∂(ν.prod μ), base ≤ B p.2 :=
    Measure.quasiMeasurePreserving_snd.ae floor
  have hint : Integrable (Function.uncurry f) (ν.prod μ) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable M ?_
    filter_upwards [hfloor2] with p hp
    change ‖√(2 * (h - p.1 ^ 2 / 2 - B p.2))‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1])
  rw [intervalIntegral.integral_of_le (by linarith)]
  change ∫ v, ∫ x, f v x ∂μ ∂ν = _
  rw [integral_integral_swap hint, ramp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [floor] with x hx
  rw [← intervalIntegral.integral_of_le (by linarith)]
  exact semicircle hx hh

private theorem quotient_bounds (b y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ (max (b + δ - y) 0 - max (b - y) 0) / δ ∧
      (max (b + δ - y) 0 - max (b - y) 0) / δ ≤ 1 := by
  have h1 : max (b - y) 0 ≤ max (b + δ - y) 0 := max_le_max (by linarith) le_rfl
  have h2 : max (b + δ - y) 0 ≤ max (b - y) 0 + δ :=
    max_le (by linarith [le_max_left (b - y) 0]) (by linarith [le_max_right (b - y) 0])
  constructor
  · exact div_nonneg (by linarith) hδ.le
  · rw [div_le_one hδ]; linarith

/-- The ramp is integrable for a well with a floor. -/
theorem integrable_ramp (μ : Measure X) [IsFiniteMeasure μ] {B : X → ℝ}
    (hB : AEMeasurable B μ) {base : ℝ} (floor : ∀ᵐ x ∂μ, base ≤ B x) (h : ℝ) :
    Integrable (fun x => max (h - B x) 0) μ := by
  refine Integrable.of_bound
    (by fun_prop : AEMeasurable (fun x => max (h - B x) 0) μ).aestronglyMeasurable
    (max (h - base) 0) ?_
  filter_upwards [floor] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le_max (by linarith) le_rfl

/-- **The right difference quotient of the ramp tends to the sublevel length**
(`ramp_right_limit`). The integrand lies in `[0, 1]` and tends to the indicator of `B ≤ b`. -/
theorem ramp_right_limit (μ : Measure X) [IsFiniteMeasure μ] {B : X → ℝ}
    (hB : Measurable B) {base : ℝ} (floor : ∀ᵐ x ∂μ, base ≤ B x) (b : ℝ) :
    Tendsto (fun δ => (ramp μ B (b + δ) - ramp μ B b) / δ) (𝓝[>] 0)
      (𝓝 (sublevelLength μ B b)) := by
  let F : ℝ → X → ℝ := fun δ x => (max (b + δ - B x) 0 - max (b - B x) 0) / δ
  have hF : ∀ δ, (ramp μ B (b + δ) - ramp μ B b) / δ = ∫ x, F δ x ∂μ := by
    intro δ
    rw [ramp, ramp, ← integral_sub (integrable_ramp μ hB.aemeasurable floor _)
      (integrable_ramp μ hB.aemeasurable floor _), ← integral_div]
  simp only [hF]
  have hlim : sublevelLength μ B b = ∫ x, ({x | B x ≤ b} : Set X).indicator 1 x ∂μ := by
    rw [integral_indicator_one (measurableSet_le hB measurable_const)]
    rfl
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · exact Eventually.of_forall fun δ =>
      (by fun_prop : AEMeasurable (F δ) μ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact Eventually.of_forall fun x => by
      obtain ⟨h0, h1⟩ := quotient_bounds b (B x) hδ
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : B x ≤ b
    · rw [indicator_of_mem (by exact hx)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      simp only [F, Pi.one_apply]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      field_simp
      ring
    · rw [indicator_of_notMem (by exact hx)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < B x - b by linarith)] with δ hδ
      simp only [F]
      rw [max_eq_right (by linarith [hδ.2]), max_eq_right (by linarith)]
      simp

/-- Equal actions below `H` give equal ramps up to `H`. -/
theorem ramp_eq_of_actions (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {B : X → ℝ} {C : Y → ℝ} (hB : AEMeasurable B μ)
    (hC : AEMeasurable C ν) {base H : ℝ} (floorB : ∀ᵐ x ∂μ, base ≤ B x)
    (floorC : ∀ᵐ y ∂ν, base ≤ C y)
    (same : ∀ t ∈ Ioo base H, action μ B t = action ν C t) {h : ℝ} (hh : base ≤ h)
    (hH : h < H) : ramp μ B h = ramp ν C h := by
  have e1 := action_velocity_integral μ hB floorB hh
  have e2 := action_velocity_integral ν hC floorC hh
  have eq : ∫ v in (-√(2 * (h - base)))..√(2 * (h - base)), action μ B (h - v ^ 2 / 2) =
      ∫ v in (-√(2 * (h - base)))..√(2 * (h - base)), action ν C (h - v ^ 2 / 2) := by
    refine intervalIntegral.integral_congr fun v _ => ?_
    rcases le_or_gt (h - v ^ 2 / 2) base with ht | ht
    · simp only [action_eq_zero_of_le μ floorB ht, action_eq_zero_of_le ν floorC ht]
    · exact same _ ⟨ht, by nlinarith [sq_nonneg v]⟩
  have := e1.symm.trans (eq.trans e2)
  exact mul_left_cancel₀ Real.pi_pos.ne' this

/-- **Pointwise recovery** (`sublevels_eq_of_actions`). Equal one-way actions on `(a, H)`
give equal sublevel lengths at every `a ≤ b < H`. The two measured wells may live on different
spaces; plateaus and atoms are allowed. -/
theorem sublevels_eq_of_actions (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {B : X → ℝ} {C : Y → ℝ} (hB : Measurable B) (hC : Measurable C)
    {base H : ℝ} (floorB : ∀ᵐ x ∂μ, base ≤ B x) (floorC : ∀ᵐ y ∂ν, base ≤ C y)
    (same : ∀ t ∈ Ioo base H, action μ B t = action ν C t) :
    ∀ b ∈ Ico base H, sublevelLength μ B b = sublevelLength ν C b := by
  intro b hb
  refine tendsto_nhds_unique (ramp_right_limit μ hB floorB b) ?_
  refine (ramp_right_limit ν hC floorC b).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < H - b by linarith [hb.2])] with δ hδ
  rw [ramp_eq_of_actions μ ν hB.aemeasurable hC.aemeasurable floorB floorC same
      (by linarith [hb.1, hδ.1]) (by linarith [hδ.2]),
    ramp_eq_of_actions μ ν hB.aemeasurable hC.aemeasurable floorB floorC same hb.1 hb.2]

/-- **Analytic version** (`sublevels_eq_of_analytic_actions`): analytic actions that agree on
a set accumulating at a point of `(a, H)` agree on `(a, H)`, hence give equal sublevels. -/
theorem sublevels_eq_of_analytic_actions (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {B : X → ℝ} {C : Y → ℝ} (hB : Measurable B) (hC : Measurable C)
    {base H t₀ : ℝ} (floorB : ∀ᵐ x ∂μ, base ≤ B x) (floorC : ∀ᵐ y ∂ν, base ≤ C y)
    (anB : AnalyticOnNhd ℝ (action μ B) (Ioo base H))
    (anC : AnalyticOnNhd ℝ (action ν C) (Ioo base H)) (ht₀ : t₀ ∈ Ioo base H)
    (freq : ∃ᶠ t in 𝓝[≠] t₀, action μ B t = action ν C t) :
    ∀ b ∈ Ico base H, sublevelLength μ B b = sublevelLength ν C b :=
  sublevels_eq_of_actions μ ν hB hC floorB floorC
    (AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq anB anC isPreconnected_Ioo ht₀ freq)

/-- **The atom at the ceiling is invisible** (`ceiling_counterexample`): unit masses at
field strength `1` and at `2` have equal (zero) actions below `H = 1`, but different sublevel
lengths at `b = 1`. So the recovery cannot be extended to `b = H`. -/
theorem ceiling_counterexample :
    (∀ t ∈ Ioo (0 : ℝ) 1, action (Measure.dirac ()) (fun _ : Unit => (1 : ℝ)) t =
      action (Measure.dirac ()) (fun _ : Unit => (2 : ℝ)) t) ∧
    sublevelLength (Measure.dirac ()) (fun _ : Unit => (1 : ℝ)) 1 ≠
      sublevelLength (Measure.dirac ()) (fun _ : Unit => (2 : ℝ)) 1 := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [action_eq_zero_of_le _ (base := 1) (Eventually.of_forall fun _ => le_rfl) ht.2.le,
      action_eq_zero_of_le _ (base := 2) (Eventually.of_forall fun _ => le_rfl)
        (by linarith [ht.2])]
  · simp [sublevelLength]

/-! ### The Abel form of the ramp and the stability estimate -/

/-- The speed is integrable on a finite well with a floor. -/
theorem integrable_speed (μ : Measure X) [IsFiniteMeasure μ] {B : X → ℝ}
    (hB : AEMeasurable B μ) {base : ℝ} (floor : ∀ᵐ x ∂μ, base ≤ B x) (t : ℝ) :
    Integrable (fun x => √(2 * (t - B x))) μ := by
  refine Integrable.of_bound
    (by fun_prop : AEMeasurable (fun x => √(2 * (t - B x))) μ).aestronglyMeasurable
    (√(2 * (t - base))) ?_
  filter_upwards [floor] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The action is monotone in the height. -/
theorem action_mono (μ : Measure X) [IsFiniteMeasure μ] {B : X → ℝ}
    (hB : AEMeasurable B μ) {base : ℝ} (floor : ∀ᵐ x ∂μ, base ≤ B x) :
    Monotone (action μ B) := fun s t hst =>
  integral_mono (integrable_speed μ hB floor s) (integrable_speed μ hB floor t)
    fun x => Real.sqrt_le_sqrt (by linarith)

/-- **Abel form.** For a monotone profile `J`, the velocity integral is an Abel transform:
`∫_{−M}^{M} J(h − v²/2) dv = √2 ∫_{base}^{h} J(u)/√(h − u) du`, `M = √(2(h − base))`. -/
theorem velocity_integral_eq_abel {J : ℝ → ℝ} (hJ : Monotone J) {base h : ℝ}
    (hh : base ≤ h) :
    ∫ v in (-√(2 * (h - base)))..√(2 * (h - base)), J (h - v ^ 2 / 2) =
      √2 * ∫ u in base..h, J u / √(h - u) := by
  set M := √(2 * (h - base)) with hMdef
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = 2 * (h - base) := Real.sq_sqrt (by linarith)
  let f : ℝ → ℝ := fun v => J (h - v ^ 2 / 2)
  have anti : AntitoneOn f (Icc 0 M) := fun x hx y _ hxy =>
    hJ (by nlinarith [hx.1])
  have mono : MonotoneOn f (Icc (-M) 0) := fun x _ y hy hxy =>
    hJ (by nlinarith [hy.2])
  have i1 : IntervalIntegrable f volume 0 M :=
    AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le hM])
  have i2 : IntervalIntegrable f volume (-M) 0 :=
    MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le (by linarith)])
  have hsym : ∫ v in (-M)..0, f v = ∫ v in 0..M, f v := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := M) f
    simp only [neg_zero] at this
    rw [← this]
    simp [f]
  -- change of variables on (0, M)
  have himage : (fun v : ℝ => h - v ^ 2 / 2) '' Ioo 0 M = Ioo base h := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      constructor
      · nlinarith [hv.2, hv.1]
      · nlinarith [hv.1]
    · intro hu
      refine ⟨√(2 * (h - u)), ⟨Real.sqrt_pos.mpr (by linarith [hu.2]), ?_⟩, ?_⟩
      · exact Real.sqrt_lt_sqrt (by linarith [hu.2]) (by linarith [hu.1])
      · change h - √(2 * (h - u)) ^ 2 / 2 = u
        rw [Real.sq_sqrt (by linarith [hu.2])]; ring
  have hcov := integral_image_eq_integral_abs_deriv_smul (s := Ioo 0 M)
    (f := fun v : ℝ => h - v ^ 2 / 2) (f' := fun v => -v) measurableSet_Ioo
    (fun v _ => by
      have := ((hasDerivAt_pow 2 v).div_const 2).const_sub h
      convert this.hasDerivWithinAt using 1
      push_cast; ring)
    (fun x hx y hy hxy => by
      have : x ^ 2 = y ^ 2 := by simp only at hxy; linarith
      exact (sq_eq_sq₀ hx.1.le hy.1.le).mp this)
    (fun u => J u / √(2 * (h - u)))
  rw [himage] at hcov
  have hright : ∫ v in Ioo 0 M, |-v| • (J (h - v ^ 2 / 2) / √(2 * (h - (h - v ^ 2 / 2)))) =
      ∫ v in Ioo 0 M, f v := by
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have : √(2 * (h - (h - v ^ 2 / 2))) = v := by
      rw [show 2 * (h - (h - v ^ 2 / 2)) = v ^ 2 by ring, Real.sqrt_sq hv.1.le]
    rw [this, abs_neg, abs_of_pos hv.1, smul_eq_mul]
    simp only [f]
    field_simp [hv.1.ne']
  rw [hright] at hcov
  have hhalf : ∫ v in 0..M, f v = ∫ u in Ioo base h, J u / √(2 * (h - u)) := by
    rw [intervalIntegral.integral_of_le hM, integral_Ioc_eq_integral_Ioo, hcov]
  have hsplit : ∫ u in Ioo base h, J u / √(2 * (h - u)) =
      (√2)⁻¹ * ∫ u in base..h, J u / √(h - u) := by
    rw [intervalIntegral.integral_of_le hh, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
    rw [Real.sqrt_mul (by norm_num)]
    field_simp
  change ∫ v in (-M)..M, f v = _
  rw [← intervalIntegral.integral_add_adjacent_intervals i2 i1, hsym, hhalf, hsplit]
  have : (√2 : ℝ) ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- **Abel form of the ramp:** `π P(h) = √2 ∫_{base}^{h} J(u)/√(h − u) du`. -/
theorem ramp_eq_abel (μ : Measure X) [IsFiniteMeasure μ] {B : X → ℝ}
    (hB : AEMeasurable B μ) {base h : ℝ} (floor : ∀ᵐ x ∂μ, base ≤ B x) (hh : base ≤ h) :
    π * ramp μ B h = √2 * ∫ u in base..h, action μ B u / √(h - u) := by
  rw [← action_velocity_integral μ hB floor hh,
    velocity_integral_eq_abel (action_mono μ hB floor) hh]

/-- The Abel kernel `1/√(h − u)` as a power. -/
theorem kernel_eq_rpow {h u : ℝ} (hu : u ≤ h) : 1 / √(h - u) = (h - u) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith), one_div]

/-- The Abel kernel is integrable up to its singularity. -/
theorem kernel_intervalIntegrable {h p q : ℝ} (hpq : p ≤ q) (hq : q ≤ h) :
    IntervalIntegrable (fun u => 1 / √(h - u)) volume p q := by
  have := (intervalIntegral.intervalIntegrable_rpow' (a := h - p) (b := h - q)
    (show (-1 : ℝ) < -(1 / 2) by norm_num)).comp_sub_left h
  simp only [sub_sub_cancel] at this
  refine this.congr fun u hu => ?_
  rw [uIoc_of_le hpq] at hu
  exact (kernel_eq_rpow (by linarith [hu.2])).symm

/-- `∫_p^q du/√(h − u) = 2(√(h − p) − √(h − q))` for `p ≤ q ≤ h`. -/
theorem kernel_integral {h p q : ℝ} (hpq : p ≤ q) (hq : q ≤ h) :
    ∫ u in p..q, 1 / √(h - u) = 2 * (√(h - p) - √(h - q)) := by
  rw [intervalIntegral.integral_congr (g := fun u => (h - u) ^ (-(1 / 2 : ℝ)))
    (fun u hu => by rw [uIcc_of_le hpq] at hu; exact kernel_eq_rpow (by linarith [hu.2]))]
  rw [intervalIntegral.integral_comp_sub_left (fun w => w ^ (-(1 / 2 : ℝ))),
    integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  norm_num
  ring

/-- **Increment of an Abel transform.** If `|d| ≤ ε` on `[base, b + δ]`, the Abel transform
`E(h) = ∫_{base}^{h} d(u)/√(h − u) du` changes by at most `4 ε √δ` from `b` to `b + δ`. -/
theorem abel_increment {d : ℝ → ℝ} (hd : Measurable d) {ε base b δ : ℝ} (hb : base ≤ b)
    (hδ : 0 < δ) (bound : ∀ u ∈ Icc base (b + δ), |d u| ≤ ε) :
    |(∫ u in base..(b + δ), d u / √(b + δ - u)) - ∫ u in base..b, d u / √(b - u)| ≤
      4 * ε * √δ := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (bound b ⟨hb, by linarith⟩)
  have intk : ∀ {h p q : ℝ}, p ≤ q → q ≤ h → base ≤ p → q ≤ b + δ →
      IntervalIntegrable (fun u => d u / √(h - u)) volume p q := by
    intro h p q hpq hq hp hqb
    refine (((kernel_intervalIntegrable hpq hq).const_mul ε)).mono_fun'
      (hd.div (by fun_prop : Measurable fun u : ℝ => √(h - u))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le hpq] at hu
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (bound u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intk hb (by linarith) le_rfl (by linarith)) (intk (by linarith) le_rfl hb le_rfl),
    add_sub_right_comm, ← intervalIntegral.integral_sub
      (intk hb (by linarith) le_rfl (by linarith)) (intk hb le_rfl le_rfl (by linarith))]
  have first : |∫ u in base..b, (d u / √(b + δ - u) - d u / √(b - u))| ≤ 2 * ε * √δ := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hb (μ := volume)
      (f := fun u => d u / √(b + δ - u) - d u / √(b - u))
      (g := fun u => ε * (1 / √(b - u) - 1 / √(b + δ - u))) ?_
      (((kernel_intervalIntegrable hb le_rfl).sub
        (kernel_intervalIntegrable hb (by linarith))).const_mul ε)
    · rw [Real.norm_eq_abs] at hle
      refine hle.trans ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (kernel_intervalIntegrable hb le_rfl) (kernel_intervalIntegrable hb (by linarith)),
        kernel_integral hb le_rfl, kernel_integral hb (by linarith)]
      have h1 : √(b - base) ≤ √(b + δ - base) := Real.sqrt_le_sqrt (by linarith)
      simp only [sub_self, Real.sqrt_zero, show b + δ - b = δ by ring]
      nlinarith
    · filter_upwards [(Set.countable_singleton b).ae_notMem volume] with u hub hu
      have hub' : u < b := lt_of_le_of_ne hu.2 hub
      have hpos : 0 < √(b - u) := Real.sqrt_pos.mpr (by linarith)
      have hk : 1 / √(b + δ - u) ≤ 1 / √(b - u) :=
        one_div_le_one_div_of_le hpos (Real.sqrt_le_sqrt (by linarith))
      rw [Real.norm_eq_abs, show d u / √(b + δ - u) - d u / √(b - u) =
        d u * (1 / √(b + δ - u) - 1 / √(b - u)) by ring, abs_mul,
        abs_of_nonpos (a := 1 / √(b + δ - u) - 1 / √(b - u)) (by linarith), neg_sub]
      exact mul_le_mul_of_nonneg_right (bound u ⟨by linarith [hu.1], by linarith⟩)
        (by linarith)
  have second : |∫ u in b..(b + δ), d u / √(b + δ - u)| ≤ 2 * ε * √δ := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le (by linarith : b ≤ b + δ)
      (μ := volume) (f := fun u => d u / √(b + δ - u))
      (g := fun u => ε * (1 / √(b + δ - u))) ?_
      ((kernel_intervalIntegrable (by linarith) le_rfl).const_mul ε)
    · rw [Real.norm_eq_abs] at hle
      refine hle.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul, kernel_integral (by linarith) le_rfl]
      simp only [show b + δ - b = δ by ring, sub_self, Real.sqrt_zero]
      ring
    · refine Eventually.of_forall fun u hu => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (bound u ⟨by linarith [hu.1], hu.2⟩) (by positivity)
  calc _ ≤ |∫ u in base..b, (d u / √(b + δ - u) - d u / √(b - u))| +
        |∫ u in b..(b + δ), d u / √(b + δ - u)| := abs_add_le _ _
    _ ≤ 4 * ε * √δ := by linarith

/-- The ramp increments are squeezed between the two sublevel lengths. -/
theorem ramp_increment_bounds (μ : Measure X) [IsFiniteMeasure μ] {B : X → ℝ}
    (hB : Measurable B) {base : ℝ} (floor : ∀ᵐ x ∂μ, base ≤ B x) (b : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    δ * sublevelLength μ B b ≤ ramp μ B (b + δ) - ramp μ B b ∧
      ramp μ B (b + δ) - ramp μ B b ≤ δ * sublevelLength μ B (b + δ) := by
  have hdiff : ramp μ B (b + δ) - ramp μ B b =
      ∫ x, (max (b + δ - B x) 0 - max (b - B x) 0) ∂μ := by
    rw [ramp, ramp, integral_sub (integrable_ramp μ hB.aemeasurable floor _)
      (integrable_ramp μ hB.aemeasurable floor _)]
  have hint : Integrable (fun x => max (b + δ - B x) 0 - max (b - B x) 0) μ :=
    (integrable_ramp μ hB.aemeasurable floor _).sub (integrable_ramp μ hB.aemeasurable floor _)
  have ind : ∀ c, δ * sublevelLength μ B c =
      ∫ x, ({x | B x ≤ c} : Set X).indicator (fun _ => δ) x ∂μ := by
    intro c
    rw [integral_indicator_const δ (measurableSet_le hB measurable_const), smul_eq_mul,
      mul_comm]
    rfl
  have iint : ∀ c, Integrable (({x | B x ≤ c} : Set X).indicator (fun _ => δ)) μ := fun c =>
    (integrable_const δ).indicator (measurableSet_le hB measurable_const)
  rw [hdiff, ind, ind]
  constructor
  · refine integral_mono (iint b) hint fun x => ?_
    by_cases hx : B x ≤ b
    · rw [indicator_of_mem (by exact hx), max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · rw [indicator_of_notMem (by exact hx)]
      linarith [max_le_max (show b - B x ≤ b + δ - B x by linarith) (le_refl (0 : ℝ))]
  · refine integral_mono hint (iint (b + δ)) fun x => ?_
    by_cases hx : B x ≤ b + δ
    · rw [indicator_of_mem (by exact hx)]
      have := max_le (a := b + δ - B x) (b := 0) (c := max (b - B x) 0 + δ)
        (by linarith [le_max_left (b - B x) 0]) (by linarith [le_max_right (b - B x) 0])
      linarith
    · rw [indicator_of_notMem (by exact hx), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      simp

/-- **Stability of the inverse problem.** If `|J₁ − J₂| ≤ ε` on `[base, H]`, then for
`base ≤ b < b + δ ≤ H`,
`L₁(b) ≤ L₂(b + δ) + 4√2 ε/(π √δ)`. (Source: Q-37(a), p. 2.) The roles of the wells can be
exchanged. -/
theorem sublevel_stability (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {B : X → ℝ} {C : Y → ℝ} (hB : Measurable B) (hC : Measurable C)
    {base H ε : ℝ} (floorB : ∀ᵐ x ∂μ, base ≤ B x) (floorC : ∀ᵐ y ∂ν, base ≤ C y)
    (gap : ∀ t ∈ Icc base H, |action μ B t - action ν C t| ≤ ε) {b δ : ℝ} (hb : base ≤ b)
    (hδ : 0 < δ) (hbH : b + δ ≤ H) :
    sublevelLength μ B b ≤ sublevelLength ν C (b + δ) + 4 * √2 * ε / (π * √δ) := by
  set d : ℝ → ℝ := fun u => action μ B u - action ν C u
  have mB := action_mono μ hB.aemeasurable floorB
  have mC := action_mono ν hC.aemeasurable floorC
  have hd : Measurable d := mB.measurable.sub mC.measurable
  -- integrability of each Abel integrand
  have intJ : ∀ {J : ℝ → ℝ}, Monotone J → (∀ t, 0 ≤ J t) → ∀ {h : ℝ}, base ≤ h →
      IntervalIntegrable (fun u => J u / √(h - u)) volume base h := by
    intro J hJ hJ0 h hh
    refine ((kernel_intervalIntegrable hh le_rfl).const_mul (J h)).mono_fun'
      (hJ.measurable.div (by fun_prop : Measurable fun u : ℝ => √(h - u))).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le hh] at hu
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (hJ0 u),
      div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (hJ hu.2) (by positivity)
  have J0B : ∀ t, 0 ≤ action μ B t := fun t => integral_nonneg fun _ => Real.sqrt_nonneg _
  have J0C : ∀ t, 0 ≤ action ν C t := fun t => integral_nonneg fun _ => Real.sqrt_nonneg _
  have abelDiff : ∀ {h : ℝ}, base ≤ h →
      π * (ramp μ B h - ramp ν C h) = √2 * ∫ u in base..h, d u / √(h - u) := by
    intro h hh
    rw [mul_sub, ramp_eq_abel μ hB.aemeasurable floorB hh,
      ramp_eq_abel ν hC.aemeasurable floorC hh, ← mul_sub,
      ← intervalIntegral.integral_sub (intJ mB J0B hh) (intJ mC J0C hh)]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [d]; ring
  have inc := abel_increment hd hb hδ (ε := ε) fun u hu => gap u ⟨hu.1, hu.2.trans hbH⟩
  have e1 := abelDiff (h := b + δ) (by linarith)
  have e2 := abelDiff (h := b) hb
  have hA : π * ((ramp μ B (b + δ) - ramp μ B b) - (ramp ν C (b + δ) - ramp ν C b)) ≤
      √2 * (4 * ε * √δ) := by
    have : π * ((ramp μ B (b + δ) - ramp μ B b) - (ramp ν C (b + δ) - ramp ν C b)) =
        √2 * ((∫ u in base..(b + δ), d u / √(b + δ - u)) - ∫ u in base..b, d u / √(b - u)) := by
      rw [show π * ((ramp μ B (b + δ) - ramp μ B b) - (ramp ν C (b + δ) - ramp ν C b)) =
        π * (ramp μ B (b + δ) - ramp ν C (b + δ)) - π * (ramp μ B b - ramp ν C b) by ring,
        e1, e2]
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans inc) (Real.sqrt_nonneg _)
  obtain ⟨l1, -⟩ := ramp_increment_bounds μ hB floorB b hδ.le
  obtain ⟨-, u2⟩ := ramp_increment_bounds ν hC floorC b hδ.le
  have hsd : 0 < √δ := Real.sqrt_pos.mpr hδ
  have key : π * δ * (sublevelLength μ B b - sublevelLength ν C (b + δ)) ≤
      4 * √2 * ε * √δ := by
    have := mul_le_mul_of_nonneg_left (show δ * sublevelLength μ B b -
      δ * sublevelLength ν C (b + δ) ≤ (ramp μ B (b + δ) - ramp μ B b) -
        (ramp ν C (b + δ) - ramp ν C b) by linarith) Real.pi_pos.le
    nlinarith
  have hδsq : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hsd
  calc (sublevelLength μ B b - sublevelLength ν C (b + δ)) * (π * √δ) * √δ
      = π * (√δ * √δ) * (sublevelLength μ B b - sublevelLength ν C (b + δ)) := by ring
    _ = π * δ * (sublevelLength μ B b - sublevelLength ν C (b + δ)) := by rw [hδsq]
    _ ≤ 4 * √2 * ε * √δ := key

/-- **Hölder version.** If the second cumulative length is `α`-Hölder with constant `K` at `b`,
the pointwise error is at most `K δ^α + 4√2 ε/(π√δ)`; balancing `δ` gives the rate
`ε^{2α/(2α+1)}` (source, p. 3). -/
theorem sublevel_holder (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {B : X → ℝ} {C : Y → ℝ} (hB : Measurable B) (hC : Measurable C)
    {base H ε K α : ℝ} (floorB : ∀ᵐ x ∂μ, base ≤ B x) (floorC : ∀ᵐ y ∂ν, base ≤ C y)
    (gap : ∀ t ∈ Icc base H, |action μ B t - action ν C t| ≤ ε) {b δ : ℝ} (hb : base ≤ b)
    (hδ : 0 < δ) (hbH : b + δ ≤ H)
    (holder : sublevelLength ν C (b + δ) ≤ sublevelLength ν C b + K * δ ^ α) :
    sublevelLength μ B b ≤ sublevelLength ν C b + K * δ ^ α + 4 * √2 * ε / (π * √δ) := by
  have := sublevel_stability μ ν hB hC floorB floorC gap hb hδ hbH
  linarith

/-- The two balanced terms of the Hölder bound have the same power of `ε`:
with `δ = ε^{2/(2α+1)}`, `δ^α = ε^{2α/(2α+1)} = ε/√δ`. -/
theorem holder_balance {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    (ε ^ (2 / (2 * α + 1))) ^ α = ε ^ (2 * α / (2 * α + 1)) ∧
      ε / √(ε ^ (2 / (2 * α + 1))) = ε ^ (2 * α / (2 * α + 1)) := by
  have hpos : 0 < 2 * α + 1 := by linarith
  constructor
  · rw [← Real.rpow_mul hε.le]; congr 1; field_simp
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le, div_eq_mul_inv, ← Real.rpow_neg hε.le,
      ← Real.rpow_one_add' hε.le]
    · congr 1; field_simp; ring
    · rw [show (1 : ℝ) + -(2 / (2 * α + 1) * (1 / 2)) = 2 * α / (2 * α + 1) by
        field_simp; ring]
      positivity

/-- **Coupling bound** used for sharpness: shifting the field strength by `δ ≥ 0` changes the
action at any height by at most `√(2δ)` times the total length. -/
theorem action_shift_le (μ : Measure X) [IsFiniteMeasure μ] {B : X → ℝ}
    (hB : AEMeasurable B μ) {base : ℝ} (floor : ∀ᵐ x ∂μ, base ≤ B x) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ℝ) :
    |action μ B h - action μ (fun x => B x + δ) h| ≤ √(2 * δ) * μ.real univ := by
  have floor' : ∀ᵐ x ∂μ, base ≤ B x + δ := by
    filter_upwards [floor] with x hx; linarith
  rw [action, action, ← integral_sub (integrable_speed μ hB floor h)
    (integrable_speed μ (hB.add_const δ) floor' h)]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (μ := μ) (C := √(2 * δ)) ?_
  · refine Eventually.of_forall fun x => ?_
    have hle : √(2 * (h - (B x + δ))) ≤ √(2 * (h - B x)) := Real.sqrt_le_sqrt (by linarith)
    have hsub : √(2 * (h - B x)) ≤ √(2 * (h - (B x + δ))) + √(2 * δ) := by
      rcases le_total (2 * (h - (B x + δ))) 0 with hn | hp
      · rw [Real.sqrt_eq_zero'.mpr hn, zero_add]
        exact Real.sqrt_le_sqrt (by linarith)
      · have hs1 := Real.sq_sqrt hp
        have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * δ by linarith)
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * (h - (B x + δ))))
          (Real.sqrt_nonneg (2 * δ))]
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith

/-- **Sharpness example.** On `[c, c + δ]` put a uniform mass `m`, with field strength the
identity; shifting the strength by `δ` (translating the mass to `[c + δ, c + 2δ]`) changes the
action by at most `√(2δ) m` at every height, but the sublevel lengths at `c + δ` differ by the
whole mass `m`. -/
theorem sharpness_example {c δ m : ℝ} (hδ : 0 < δ) (hm : 0 ≤ m) :
    let μ : Measure ℝ := ENNReal.ofReal (m / δ) • volume.restrict (Icc c (c + δ))
    (∀ h, |action μ id h - action μ (fun x => id x + δ) h| ≤ √(2 * δ) * m) ∧
      sublevelLength μ id (c + δ) - sublevelLength μ (fun x => id x + δ) (c + δ) = m := by
  intro μ
  have hval : ∀ s : Set ℝ, μ.real s =
      m / δ * (volume (s ∩ Icc c (c + δ))).toReal := by
    intro s
    simp only [μ, measureReal_def, smul_apply, Measure.restrict_apply' measurableSet_Icc,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hm hδ.le)]
  have hμuniv : μ.real univ = m := by
    rw [hval, univ_inter, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    field_simp
    ring
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  have floor : ∀ᵐ x ∂μ, c ≤ id x :=
    (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _).mono fun x hx => hx.1
  refine ⟨fun h => ?_, ?_⟩
  · simpa [hμuniv] using action_shift_le μ measurable_id.aemeasurable floor hδ.le h
  · have h1 : sublevelLength μ id (c + δ) = m := by
      rw [← hμuniv, sublevelLength, hval, hval, univ_inter]
      congr 3
      ext x; simp only [id, mem_inter_iff, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨h.2, h⟩
    have h2 : sublevelLength μ (fun x => id x + δ) (c + δ) = 0 := by
      rw [sublevelLength, hval]
      have : {x : ℝ | id x + δ ≤ c + δ} ∩ Icc c (c + δ) = {c} := by
        ext x; simp only [id, mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2, -⟩; linarith
        · rintro rfl; exact ⟨le_rfl, le_rfl, by linarith⟩
      rw [this, Real.volume_singleton]
      simp
    rw [h1, h2, sub_zero]

end PlasmaLean.Kinetic.MirrorSublevelInverse
