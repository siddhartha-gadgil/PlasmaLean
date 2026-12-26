module

public import PlasmaLean.Design.PedestalEdgeTemperature
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Tactic

/-!
# A positive two-momentum Vlasov front for the stable ideal tilt

The line coordinate and SI potential are shared by the two portions of
the distribution. The second scalar potential turns and returns to minus
infinity, carrying the reversal of one component of the tangent field.
-/
public section
noncomputable section
namespace PlasmaLean.Design.ReflectedThermalPedestal
open Real MeasureTheory Set

/-- Round N-330 bisector parameters. The two input field directions have
positive projection on the sum, and opposite nonzero transverse projections. -/
theorem bisector_margins {z v b S u w μp : ℝ} (zlo : 4.89 ≤ z) (zhi : z ≤ 5)
    (vlo : 1.6 ≤ v ^ 2) (vhi : v ^ 2 ≤ 2) (blo : 26.207 ≤ b) (bhi : b ≤ 26.209)
    (length : 0 < S) (sum : S ^ 2 = 25 + b + 10 * z)
    (projection : S * u = 25 + 5 * z) (positive : 0 < w)
    (cross : S ^ 2 * w ^ 2 = 25 * v ^ 2) (pressure : 0.603 ≤ μp) :
    4.8 < u ∧ 0.6 < w ∧ w ^ 2 / μp < 0.84 := by
  have hs : 100 < S ^ 2 := by linarith
  have ht : S ^ 2 < 102 := by linarith
  have hS : S < 10.2 := by nlinarith [sq_nonneg (S - 10.2)]
  have hw : w ^ 2 < 0.5 := by
    by_contra! h
    nlinarith only [cross, vhi, mul_pos (sub_pos.mpr hs) (sq_pos_of_pos positive), h]
  refine ⟨?_, ?_, (div_lt_iff₀ (by linarith : 0 < μp)).mpr (by linarith)⟩
  · by_contra! h
    nlinarith only [projection, zlo, hS, mul_nonneg (sub_nonneg.mpr h) length.le]
  · by_contra! h
    have hp : 0 ≤ 0.6 + w := by linarith
    have h' : w ^ 2 ≤ 0.36 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h) hp]
    nlinarith only [cross, vlo, mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg w), h']

/-- Integrability of the turning-point singularity under the linear
lower bound from the strictly negative density derivative. -/
theorem turning_integrable {c D : ℝ} (hD : 0 < D) :
    IntegrableOn (fun s : ℝ => c * s ^ (-(1 / 2) : ℝ)) (Ioc 0 D) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le]
  exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)) (a := 0)
    (b := D)).const_mul c

/-- Finite time to reach any fixed negative potential on the reflected
branch. The linear lower bound follows on each compact interval from the
positive derivative of the energy factor at zero and positivity elsewhere. -/
theorem quadrature_finite {F : ℝ → ℝ} {c D : ℝ} (hD : 0 < D) (hc : 0 < c)
    (regular : Measurable F) (rise : ∀ x ∈ Ioc 0 D, c * x ≤ F x) :
    IntegrableOn (fun x => (Real.sqrt (F x))⁻¹) (Ioc 0 D) := by
  apply (turning_integrable (c := (Real.sqrt c)⁻¹) hD).mono'
    (regular.sqrt.inv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  have px : 0 < x := hx.1
  have lower : Real.sqrt c * Real.sqrt x ≤ Real.sqrt (F x) := by
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (rise x hx)
  have inv := inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr px)) lower
  change ‖(Real.sqrt (F x))⁻¹‖ ≤ (Real.sqrt c)⁻¹ * x ^ (-(1 / 2) : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.rpow_neg px.le, ← Real.sqrt_eq_rpow]
  simpa [mul_inv_rev, mul_comm] using inv

/-- In reflected energy coordinates the regular second-order equation
also holds right at the turning point. The magnetic slope at the turn is zero. -/
theorem reflected_energy {C : ℝ → ℝ} {x w a d h : ℝ}
    (potential : HasDerivAt C d a)
    (balance : h ^ 2 = w ^ 2 * (2 * C a - 1))
    (turn : C a = 1 / 2) (pressureSlope : d < 0) (field : 0 < w)
    (newton : x = w ^ 2 * deriv C a) : h = 0 ∧ x < 0 := by
  rw [potential.deriv] at newton
  constructor
  · nlinarith [turn, balance]
  · rw [newton]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos field) pressureSlope

/-- The independent coordinate energies give the exact normal stress
in the kinetic layer, including the cold background. -/
theorem normal_balance {a' b' u w κ μp C₁ C₂ cold : ℝ}
    (first : a' ^ 2 = u ^ 2 + 2 * μp * (1 - C₁))
    (second : b' ^ 2 = w ^ 2 * (2 * C₂ - 1)) (amplitude : κ * μp = w ^ 2) :
    a' ^ 2 + b' ^ 2 + 2 * μp * (C₁ + κ * (1 - C₂) + cold) =
      u ^ 2 + w ^ 2 + 2 * μp * (1 + cold) := by
  linear_combination first + second + (2 - 2 * C₂) * amplitude

/-- The upper bound on the kinetic normal pressure is larger than the
imposed hot-to-cold jump because the reflected portion is populated inside. -/
theorem pressure_fraction {C₁ C₂ κ : ℝ} (h₁ : C₁ ≤ 1) (h₂ : 1 / 2 ≤ C₂)
    (pos : 0 ≤ κ) (cap : κ < 0.85) : C₁ + κ * (1 - C₂) < 1.425 := by
  nlinarith only [h₁, cap, mul_nonneg pos (sub_nonneg.mpr h₂)]

/-- A wall at 8.5 cm from the monotone half-pressure location is beyond
the common 0.406 T m tail threshold; the other potential is placed separately. -/
theorem wall_cutoffs {a b Y₁ Y₂ : ℝ} (depth : 4.8 * 0.085 ≤ a) (returning : b ≤ -0.406)
    (tag₁ : -0.404 ≤ Y₁) (tag₂ : Y₂ ≤ 0.404) :
    0.001 < a + Y₁ ∧ b + Y₂ < -0.001 := by constructor <;> linarith

/-- Reversing the signed momentum on the returning branch gives the same
one-term tail bound. Both terms sum with nonnegative species weight. -/
theorem combined_tail {H₁ H₂ κ : ℝ} (first : H₁ < 1e-13) (second : H₂ ≤ 1e-13)
    (pos : 0 ≤ κ) (cap : κ ≤ 0.85) : H₁ + κ * H₂ < 1.85e-13 := by
  nlinarith only [first, cap, mul_nonneg pos (sub_nonneg.mpr second)]

/-- Edge pressure temperature in keV for the retuned hot preparation
and a uniform one-eV cold background with density fraction 10⁻¹⁰. -/
theorem species_edge {C H T : ℝ} (hotDensity : 0 ≤ C) (temp : 0 ≤ T) (tail : H < 1.85e-13)
    (trace : 3 * (C + 1e-10) * T ≤ 2 * (15 + (15 - 0.0005) * 1e-10) * H +
      3 * 0.001 * 1e-10) : T < 0.020 := by
  nlinarith only [hotDensity, temp, tail, trace, mul_nonneg hotDensity temp]

/-- Total gross kinetic flux at the same wall for all three species
and the uniform cold gas, in W/m². -/
theorem gross_flux {hot cold : ℝ}
    (tails : hot ≤ 3e8 * (15 * 1.602176634e-16) * 2e20 * 1.85e-13)
    (background : cold < 0.0012) : hot + cold < 27 := by linarith

/-- One device dilation is sufficient for a fixed pair of required cold
and hot clearances, both measured before dilation in common physical units. -/
theorem dilation {gap inner cold hot : ℝ} (hg : 0 < gap) (hi : 0 < inner) :
    ∃ L : ℝ, 1 ≤ L ∧ cold < L * gap ∧ hot < L * inner := by
  refine ⟨1 + max 0 (max (cold / gap) (hot / inner)), ?_, ?_, ?_⟩
  · linarith only [le_max_left 0 (max (cold / gap) (hot / inner))]
  · apply (div_lt_iff₀ hg).mp
    linarith only [(le_max_left (cold / gap) (hot / inner)).trans (le_max_right 0 _)]
  · apply (div_lt_iff₀ hi).mp
    linarith only [(le_max_right (cold / gap) (hot / inner)).trans (le_max_right 0 _)]

end PlasmaLean.Design.ReflectedThermalPedestal
