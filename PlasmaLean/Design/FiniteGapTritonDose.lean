module

public import PlasmaLean.Design.ThermalSheetFirstContact
public import PlasmaLean.Design.UniformTiltedCollar
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Triton first arrivals across a nineteen-millimetre vacuum gap

The finite-temperature obstruction uses the 195–255 keV triton band. Its
small but positive mass suffices for the prescribed absolute gross wall
power monitor. Lengths are in metres and the finite flight is in seconds.
-/

public section
noncomputable section
namespace PlasmaLean.Design.FiniteGapTritonDose

open MeasureTheory Set
open PlasmaLean.Contract

/-- A conservative enclosure of the exact exponential interval mass at
the two endpoints of the selected hot triton window. -/
theorem exponential_band : 7.9e-6 < 3.6 * (Real.exp (-13) - Real.exp (-17)) := by
  have epos := Real.exp_pos (1 : ℝ)
  have ehi : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
  have elo : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have p₁ := pow_le_pow_left₀ epos.le ehi 13
  have p₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) elo 4
  have pos₁ : 0 < Real.exp 1 ^ 13 := by positivity
  have pos₂ : 0 < Real.exp 1 ^ 4 := by positivity
  have a : 1 / (2.72 : ℝ)^13 ≤ Real.exp (-13) := by
    rw [Real.exp_neg, ← one_div, show (13 : ℝ) = (13 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
    exact one_div_le_one_div_of_le pos₁ p₁
  have b : Real.exp (-4) ≤ (0.02 : ℝ) := by
    rw [Real.exp_neg, ← one_div, show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
    exact (div_le_iff₀ pos₂).mpr (by linarith only [p₂])
  have h := mul_le_mul a (by linarith only [b] : (0.98 : ℝ) ≤ 1 - Real.exp (-4))
    (by norm_num) (Real.exp_pos _).le
  rw [show (-17 : ℝ) = (-13 : ℝ) + (-4 : ℝ) by norm_num, Real.exp_add]
  linarith only [h]

/-- The unnormalized relativistic triton number measure of the 195–255 keV
window with energy divided by 15 keV. Its total normalization is below one
for the stated triton temperature. -/
theorem juttner_band {τ : ℝ} (nonneg : 0 ≤ τ) :
    7.9e-6 < ∫ x in (13 : ℝ)..17,
      Real.sqrt x * Real.exp (-x) * (1 + τ * x) * Real.sqrt (1 + τ*x/2) := by
  have weighted := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (13 : ℝ) ≤ 17)
    (f := fun x : ℝ => 3.6 * Real.exp (-x))
    (g := fun x : ℝ => Real.sqrt x * Real.exp (-x) * (1 + τ*x) * Real.sqrt (1 + τ*x/2))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (by
      intro x hx
      have xτ := mul_nonneg nonneg (show 0 ≤ x by linarith [hx.1])
      have a : 3.6 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith [hx.1])
      have b : 1 ≤ 1 + τ*x := by linarith
      have c : 1 ≤ Real.sqrt (1 + τ*x/2) := Real.one_le_sqrt.mpr (by linarith)
      calc
        _ = (3.6 : ℝ) * Real.exp (-x) * 1 * 1 := by ring
        _ ≤ _ := by gcongr)
  have deriv (x : ℝ) : HasDerivAt (fun y : ℝ => -3.6 * Real.exp (-y))
      (3.6 * Real.exp (-x)) x := by
    convert (((hasDerivAt_id x).neg.exp).const_mul (-3.6)) using 1 <;> simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => deriv r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at weighted
  linarith only [exponential_band, weighted]

/-- Isotropic solid angle fraction of a cone of half-angle 0.07 radians. -/
theorem cone_fraction : 0.0012 < (1 - Real.cos 0.07) / 2 := by
  have s := Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 0.035)
  have h := mul_self_le_mul_self (by norm_num : 0 ≤ (0.035 : ℝ) - 0.035 ^ 3 / 6) s
  have two := Real.cos_two_mul' (0.035 : ℝ)
  rw [show (0.07 : ℝ) = 2*0.035 by norm_num]
  nlinarith only [two, h, Real.sin_sq_add_cos_sq (0.035 : ℝ)]

/-- The selected band on the relativistic triton mass shell at measured SI
values of rest mass and the speed of light. Here x is kinetic/rest energy. -/
theorem speed_window {c x v : ℝ} (cl : 2.997e8 ≤ c) (ch : c ≤ 3e8)
    (xl : 6.915e-5 ≤ x) (xh : x ≤ 9.12e-5) (vp : 0 ≤ v)
    (shell : v ^ 2 * (1 + x) ^ 2 = x * (2 + x) * c ^ 2) :
    3.52e6 ≤ v ∧ v ≤ 4.1e6 := by
  have cp : 0 ≤ c := by linarith
  have xp : 0 ≤ x := by linarith
  have low : 6.915e-5 * 2 * (2.997e8 : ℝ)^2 ≤ x * (2+x) * c ^ 2 := by
    gcongr
    linarith
  have high : x * (2+x) * c ^ 2 ≤ 9.12e-5 * (2+9.12e-5) * (3e8 : ℝ)^2 := by gcongr
  constructor
  · by_contra! fail
    have h : v ^ 2 * (1+x) ^ 2 ≤ (3.52e6 : ℝ)^2 * (1+9.12e-5)^2 := by gcongr
    linarith only [shell, h, low]
  · by_contra! fail
    have h : (4.1e6 : ℝ)^2 * 1^2 ≤ v ^ 2 * (1+x) ^ 2 := by
      gcongr
      linarith
    linarith only [shell, h, high]

/-- The direction of a triton in the selected cavity turns on the unit
sphere at angular speed below the stated budget, in radians per second. -/
theorem angular_speed {q B m γ : ℝ} (charge : q ≤ 1.603e-19) (b₀ : 0 ≤ B)
    (b₁ : B ≤ 5.12) (mass : 4.99e-27 ≤ m) (relativistic : 1 ≤ γ) :
    q * B / (γ * m) ≤ 1.65e8 := by
  have mp : 0 < m := by linarith
  have gp : 0 < γ := by linarith
  have num := mul_le_mul charge b₁ b₀ (by norm_num)
  have den := mul_le_mul relativistic mass (by norm_num) gp.le
  apply (div_le_iff₀ (mul_pos gp mp)).mpr
  linarith only [num, den]

/-- The chosen stopping time leaves the worst selected velocity angle
at most a right angle all the way to contact. -/
theorem flight_time : 0 < (Real.pi/2 - 0.07) / 1.65e8 ∧
    (Real.pi/2 - 0.07) / 1.65e8 < 9.1e-9 := by
  constructor <;> linarith only [Real.pi_gt_d2, Real.pi_lt_d4]

/-- Up to the common stopping time the reference velocity has nonnegative
projection and is a lower bound for a direction within the angular budget. -/
theorem angle_projection {θ t v : ℝ} (t₀ : 0 ≤ t)
    (time : t ≤ (Real.pi / 2 - 0.07) / 1.65e8) (vel : 0 ≤ v)
    (θ₀ : 0 ≤ θ) (turn : θ ≤ 0.07 + 1.65e8 * t) :
    0 ≤ v * Real.cos (0.07 + 1.65e8 * t) ∧
    v * Real.cos (0.07 + 1.65e8 * t) ≤ v * Real.cos θ := by
  have quarter : 0.07 + 1.65e8 * t ≤ Real.pi / 2 := by linarith only [time]
  constructor
  · apply mul_nonneg vel
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [t₀, Real.pi_pos], quarter⟩
  · exact mul_le_mul_of_nonneg_left
      (Real.cos_le_cos_of_nonneg_of_le_pi θ₀ (by linarith only [quarter, Real.pi_pos]) turn) vel

/-- Integrate the angular-speed comparison on the entire flight. The
reference speed and angular velocity are constant. -/
theorem projected_flight {v ω α T : ℝ} (ω₀ : 0 < ω) (T₀ : 0 ≤ T)
    (finish : α + ω * T = Real.pi / 2) (w : ℝ → ℝ)
    (regular : IntervalIntegrable w volume 0 T)
    (speed : ∀ t ∈ Icc 0 T, v * Real.cos (α + ω * t) ≤ w t) :
    v * (1 - Real.sin α) / ω ≤ ∫ t in (0 : ℝ)..T, w t := by
  have mono := intervalIntegral.integral_mono_on T₀
    (f := fun x : ℝ => v * Real.cos (α + ω*x))
    (Continuous.intervalIntegrable (by fun_prop) _ _) regular speed
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => (v/ω) * Real.sin (α + ω*y))
      (v * Real.cos (α + ω*x)) x := by
    have h : HasDerivAt (fun y : ℝ => α + ω*y) ω x := by
      simpa using ((hasDerivAt_id x).const_mul ω).const_add α
    convert h.sin.const_mul (v/ω) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), finish, Real.sin_pi_div_two] at mono
  convert mono using 1
  ring_nf

/-- Taylor lower bound along the straight chord parameterized on [0,1].
The signed-distance Hessian has lower bound -0.05 times the identity, so
the directional derivative loses at most 0.05 times the squared chord. -/
theorem chord_distance {s ds : ℝ → ℝ} {projection length : ℝ}
    (regular : ContinuousOn s (Icc 0 1))
    (direction : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt s (ds x) x)
    (semiconvex : ∀ x ∈ Ioo (0 : ℝ) 1, projection - 0.05 * length ^ 2 * x ≤ ds x) :
    s 0 + projection - 0.05 * length ^ 2 / 2 ≤ s 1 := by
  simpa using ThermalSheetFirstContact.flight_lower (by norm_num : (0 : ℝ) ≤ 1)
    regular direction semiconvex

/-- The projected reach still crosses a 19.05 mm gap after paying the birth
depth and a negative curvature budget over the full Euclidean chord. -/
theorem reaches_liner {v projection s : ℝ} (vel : 3.52e6 ≤ v)
    (reach : v * (1 - Real.sin 0.07) / 1.65e8 ≤ projection)
    (geometry : -0.0006 + projection - 0.05 * 0.04 ^ 2 / 2 ≤ s) :
    0.01905 < s := by
  have a := Real.sin_le (by norm_num : (0 : ℝ) ≤ 0.07)
  have m := mul_le_mul vel (by linarith only [a] : (0.93 : ℝ) ≤ 1 - Real.sin 0.07)
    (by norm_num) (show 0 ≤ v by linarith)
  linarith only [m, reach, geometry]

/-- A total interruption hazard of at most a million per second leaves
over 99 percent of the selected first flights uninterrupted. -/
theorem survival {rate T : ℝ} (r₀ : 0 ≤ rate) (rh : rate ≤ 1e6)
    (th : T ≤ 9.1e-9) : 0.99 ≤ Real.exp (-rate*T) := by
  have upper := mul_le_mul_of_nonneg_left th r₀
  linarith only [upper, rh, Real.add_one_le_exp (-rate*T)]

/-- The lower first-contact incident energy per unit plasma
area, under a common survival probability for the selected cohort. -/
theorem first_arrival_dose {dose : ℝ}
    (count : 5e19 * 0.0006 * 0.99 * 7.9e-6 * 0.0012 * 0.99 *
      (195 * 1.602176634e-16) ≤ dose) : 8.7e-6 < dose := by linarith

/-- Even an 800 W/m² gross cap on a 1.1-area-ratio liner fails within
9.1 ns for the specified measured first-incidence monitor. -/
theorem excludes_gross_performance {spec : PulseSpec} {history : PulseHistory spec.duration}
    {ratio T : ℝ} (start : 0 ≤ T) (endTime : T ≤ spec.duration) (early : T ≤ 9.1e-9)
    (ar₀ : 0 ≤ ratio) (ar₁ : ratio ≤ 1.1) (cap : (spec.wallFluxLimit : ℝ) ≤ 800)
    (reg : IntervalIntegrable history.wallHeatFlux volume 0 T)
    (monitor : 8.7e-6 ≤ ratio * ∫ t in (0 : ℝ)..T, history.wallHeatFlux t) :
    ¬ FinitePulsePerformance spec history := by
  intro ok
  have bound := intervalIntegral.integral_mono_on start reg
    (g := fun _ => (800 : ℝ)) intervalIntegrable_const (by
      intro t ht
      exact ((ok.maintained.2.wall t ⟨ht.1, ht.2.trans endTime⟩).2.2).trans cap)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at bound
  have budget : ratio * (T * 800) ≤ 1.1 * (9.1e-9 * (800 : ℝ)) := by gcongr
  linarith only [monitor, mul_le_mul_of_nonneg_left bound ar₀, budget]

/-- No pulse duration achieves the nominal absorbed gain and the gross wall
readout for this sharp launch. The short-duration inventory and reaction
assumptions are exactly those used on the fixed-clearance N-330 branch.
The measured dose is only needed if the pulse reaches the flight horizon. -/
theorem no_duration_break_even {spec : PulseSpec} {history : PulseHistory spec.duration}
    {Q scale ratio T : ℝ} (hQ : 0 < Q) (target : 1 ≤ Q)
    (goal : spec.goal = .absorbedGain Q hQ)
    (positive : 0 < scale) (paid : scale ≤ (history.startupAbsorbed : ℝ))
    (events : history.fusion.total spec.duration ≤
      scale * (17589000 * 0.18 * spec.duration))
    (start : 0 ≤ T) (early : T ≤ 9.1e-9) (ar₀ : 0 ≤ ratio) (ar₁ : ratio ≤ 1.1)
    (cap : (spec.wallFluxLimit : ℝ) ≤ 800)
    (measured : T ≤ spec.duration → IntervalIntegrable history.wallHeatFlux volume 0 T ∧
      8.7e-6 ≤ ratio * ∫ t in (0 : ℝ)..T, history.wallHeatFlux t) :
    ¬ FinitePulsePerformance spec history := by
  by_cases long : T ≤ spec.duration
  · obtain ⟨reg, dose⟩ := measured long
    exact excludes_gross_performance start long early ar₀ ar₁ cap reg dose
  · exact UniformTiltedCollar.no_short_break_even hQ target goal positive paid events (by linarith)

end PlasmaLean.Design.FiniteGapTritonDose
