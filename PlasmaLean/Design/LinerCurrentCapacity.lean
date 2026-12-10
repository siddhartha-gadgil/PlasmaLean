module

public import PlasmaLean.Design.FixedGuideTiltedSheet
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ampère current across a finite shaped-wall liner gap

The two measured meridional periods give the source current through one fixed
planar annular section. The carrier bound uses the two charge inventories on
this section, independently of the velocity distributions. The last estimates
also allow a change of electric flux during a finite pulse.
-/

public section
noncomputable section
namespace PlasmaLean.Design.LinerCurrentCapacity

open MeasureTheory Filter
open scoped Topology

/-- The axial component on the wide round reference exceeds five tesla. -/
theorem wide_axial {a z μ : ℝ} (a₀ : 0 ≤ a) (a₁ : a ≤ 0.70)
    (μ₀ : 1.256e-6 ≤ μ) (z₀ : 0 ≤ z)
    (matchField : z ^ 2 * (1 + a ^ 2 / 32) = 25 + 2 * μ * 480652.9902) :
    5 < z := by
  by_contra! small
  have za := mul_self_le_mul_self z₀ small
  have aa := mul_self_le_mul_self a₀ a₁
  have cap := mul_le_mul_of_nonneg_right za (by positivity : 0 ≤ 1 + a ^ 2 / 32)
  nlinarith only [cap, aa, matchField, μ₀]

/-- The normalized exterior meridional period has a strict margin above
eight megaamperes at the four-metre length scale. -/
theorem wide_period {a z μ : ℝ} (a₀ : 0.68 ≤ a) (z₀ : 5 ≤ z)
    (μ₀ : 0 < μ) (μ₁ : μ ≤ 1.257e-6) :
    8e6 < 2 * Real.pi * 4 * a ^ 2 * (Real.sqrt 2 / 8) * z / μ := by
  have root : (1.408 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have freq : (0.176 : ℝ) ≤ Real.sqrt 2 / 8 := by
    linarith
  have bound : 2 * (3.14 : ℝ) * 4 * 0.68 ^ 2 * 0.176 * 5 ≤
      2 * Real.pi * 4 * a ^ 2 * (Real.sqrt 2 / 8) * z := by
    gcongr
    exact Real.pi_gt_d2.le
  exact (lt_div_iff₀ μ₀).mpr (by linarith)

/-- A strict source-current requirement persists under the actual convergence
of the exterior period, including zero inner meridional circulation. -/
theorem eventually_required {ι : Type*} {l : Filter ι} {current : ι → ℝ} {limit : ℝ}
    (measured : Tendsto current l (𝓝 limit)) (nominal : 8e6 < limit) :
    ∀ᶠ i in l, 8e6 < current i := tendsto_const_nhds.eventually_lt measured nominal

/-- Integrating the speed bound against positive and negative charge-number
measures on a fixed section. The normal velocities are signed in the same orientation. -/
theorem causal_carrier_current {X : Type*} [MeasurableSpace X]
    (pos neg : Measure X) [IsFiniteMeasure pos] [IsFiniteMeasure neg]
    (u v : X → ℝ) {e c : ℝ} (charge : 0 ≤ e)
    (hu : Integrable u pos) (hv : Integrable v neg)
    (outward : ∀ᵐ x ∂pos, u x ≤ c) (inward : ∀ᵐ x ∂neg, -c ≤ v x) :
    e * ((∫ x, u x ∂pos) - ∫ x, v x ∂neg) ≤
      e * c * (pos.real Set.univ + neg.real Set.univ) := by
  have hp := integral_mono_ae hu (integrable_const c) outward
  have hn := integral_mono_ae (integrable_const (-c)) hv inward
  simp only [integral_const, smul_eq_mul] at hp hn
  calc
    _ ≤ e * (pos.real Set.univ * c - neg.real Set.univ * (-c)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hp hn) charge
    _ = _ := by ring

/-- Polar area bound over one radian for any two ordered nested graphs. -/
theorem polar_area_element {inner outer radius width : ℝ}
    (inner₀ : 0 ≤ inner) (order : inner ≤ outer) (cap : outer ≤ radius)
    (gap : outer - inner ≤ width) :
    (outer ^ 2 - inner ^ 2) / 2 ≤ radius * width := by
  have h₁ : (outer + inner) / 2 ≤ radius := by linarith
  have h₂ : 0 ≤ (outer + inner) / 2 := by linarith
  calc
    _ = ((outer + inner) / 2) * (outer - inner) := by ring
    _ ≤ radius * width := mul_le_mul h₁ gap (sub_nonneg.mpr order) (h₂.trans h₁)

/-- The selected forty-micrometre polar gap occupies less than the given
cross-sectional area in square metres. -/
theorem close_section {area width : ℝ} (w₀ : 0 ≤ width) (gap : width ≤ 40e-6)
    (polar : area ≤ 2 * Real.pi * 2.81 * width) : area < 7.1e-4 := by
  have cap : 2 * Real.pi * 2.81 * width ≤ 2 * (3.15 : ℝ) * 2.81 * 40e-6 := by
    gcongr
    exact Real.pi_lt_d2.le
  linarith

/-- The total charge-number inventory may be supplied directly or inferred
from the separate densities of both signs on the meridional section. -/
theorem inventory_capacity {current count area : ℝ} (pos : 0 ≤ area)
    (causal : current ≤ 1.602176634e-19 * 299792458 * count)
    (inventory : count ≤ 2e20 * area) : current ≤ 9.61e9 * area := by
  linarith only [causal, inventory, pos]

/-- A forty-micrometre gap has a signed conduction deficit above 1.17 MA.
This conclusion also applies to time-averaged currents under the same bounds. -/
theorem close_deficit {required conducted area : ℝ} (need : 8e6 ≤ required)
    (cap : conducted ≤ 9.61e9 * area) (geometry : area ≤ 7.1e-4) :
    conducted < 6.83e6 ∧ 1.17e6 < required - conducted := by
  constructor <;> linarith

/-- Any carrier-only repair retaining both periods at the stated density
requires more than 47 micrometres of radial width at the stated outer radius. -/
theorem minimum_width {required area width : ℝ} (need : 8e6 ≤ required)
    (cap : required ≤ 9.61e9 * area) (w₀ : 0 ≤ width)
    (polar : area ≤ 2 * Real.pi * 2.81 * width) : 47e-6 < width := by
  by_contra! small
  have h : 2 * Real.pi * 2.81 * width ≤ 2 * (3.15 : ℝ) * 2.81 * 47e-6 := by
    gcongr
    exact Real.pi_lt_d2.le
  linarith

/-- Density needed in the forty-micrometre gap, if the number inventory for
each charge sign is bounded by the same section-mean value times area. -/
theorem minimum_density {n area current : ℝ} (n₀ : 0 ≤ n)
    (cap : current ≤ 2 * 1.602176634e-19 * 299792458 * n * area)
    (geometry : area ≤ 7.1e-4) (need : 8e6 ≤ current) : 1.17e20 < n := by
  have h := mul_le_mul_of_nonneg_left geometry
    (by positivity : 0 ≤ 2 * (1.602176634e-19 : ℝ) * 299792458 * n)
  linarith

/-- In a stationary forty-micrometre repair, the required change in the
original difference of the two magnetic circulations exceeds 1.46 tesla metres.
If both loop lengths are at most 18 m, this costs over 81 mT in the sum of the
supremum trace errors. -/
theorem trace_error {μ required conducted loss innerError outerError : ℝ}
    (permeability : 1.256e-6 ≤ μ) (missing : 1.17e6 < required - conducted)
    (ampere : loss = μ * (required - conducted))
    (trace : loss ≤ 18 * (innerError + outerError)) :
    1.46 < loss ∧ 0.081 < innerError + outerError := by
  have h := mul_le_mul_of_nonneg_right permeability
    (show 0 ≤ required - conducted by linarith)
  constructor <;> linarith

/-- The required change in the area-averaged normal electric field on a
fixed meridional section per second of prescribed mean magnetic circulation. -/
theorem displacement_per_time {T deficit area ε ΔE : ℝ}
    (duration : 0 < T) (missing : 1.17e6 < deficit)
    (a₀ : 0 ≤ area) (a₁ : area ≤ 7.1e-4)
    (ε₀ : 0 ≤ ε) (ε₁ : ε ≤ 8.86e-12)
    (maxwell : T * deficit = ε * area * ΔE) : 1.85e20 * T < ΔE := by
  have pos : 0 < T * deficit := mul_pos duration (by linarith)
  have epos : 0 ≤ ΔE := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ε₀ a₀) h.le
    linarith
  have h : ε * area * ΔE ≤ 8.86e-12 * 7.1e-4 * ΔE := by gcongr
  have impulse := mul_lt_mul_of_pos_left missing duration
  linarith

/-- On the 1.5-second gate this endpoint change exceeds 2.7 × 10²⁰ V/m. -/
theorem displacement_nominal {T ΔE : ℝ} (duration : 1.5 ≤ T)
    (slope : 1.85e20 * T < ΔE) : 2.7e20 < ΔE := by linarith

end PlasmaLean.Design.LinerCurrentCapacity
