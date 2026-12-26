module

public import PlasmaLean.Design.FixedGuideTiltedSheet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth incompressible helical trial for the tilted pressure sheet

The radial displacement is the same as the rigid translation. Adding an
axial and an azimuthal component lowers its magnetic bending cost. The two
shape components are regular polynomials in cross-sectional Cartesian
coordinates. The note describes the vacuum flux constraints of the trial.
-/

public section
noncomputable section
namespace PlasmaLean.Design.HelicalTrialTilt

open MeasureTheory Filter
open scoped Topology

/-- Normalized core bending factor for pitch squared `t` and adjustable
axial displacement coefficient `b`. -/
@[expose] def bending (t b : ℝ) : ℝ :=
  1 + (b ^ 2 - 2 * b) * t / 4 + b ^ 2 * t ^ 2 / 6

/-- Cylindrical divergence times radius and divided by the common cosine.
The correction to the azimuthal velocity cancels the axial divergence. -/
theorem divergence_cancel (r k b : ℝ) :
    1 - (1 - b * k ^ 2 * r ^ 2) - b * k ^ 2 * r ^ 2 = 0 := by ring

/-- Integrating the physical squared displacement over each circular
cross-section, after its common angular factor has been removed. -/
theorem radial_integral (a k b : ℝ) :
    (∫ r in (0 : ℝ)..a, r * (1 + (1 - b * k ^ 2 * r ^ 2) ^ 2 +
      b ^ 2 * k ^ 2 * r ^ 2)) = a ^ 2 * bending ((k * a) ^ 2) b := by
  let F (r : ℝ) := r ^ 2 + ((b ^ 2 - 2*b) * k ^ 2 / 4) * r ^ 4 +
    (b ^ 2 * k ^ 4 / 6) * r ^ 6
  have dF (x : ℝ) : HasDerivAt F
      (x * (1 + (1 - b * k ^ 2 * x ^ 2) ^ 2 + b ^ 2 * k ^ 2 * x ^ 2)) x := by
    dsimp [F]
    convert (((hasDerivAt_pow 2 x).add
      ((hasDerivAt_pow 4 x).const_mul ((b ^ 2 - 2*b) * k ^ 2 / 4))).add
      ((hasDerivAt_pow 6 x).const_mul (b ^ 2 * k ^ 4 / 6))) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => dF r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F, bending]
  ring

/-- Completion of the square bounds the entire trial family, including
the rigid member at b = 0. -/
theorem family_lower {t : ℝ} (t₀ : 0 ≤ t) (b : ℝ) :
    1 - t / 4 ≤ bending t b := by
  unfold bending
  nlinarith only [mul_nonneg t₀ (sq_nonneg (b - 1)), sq_nonneg (b*t)]

/-- The nonrigid member strictly reduces the rigid bending cost at the
two smaller cell tilts. -/
theorem improves_rigid {t : ℝ} (lo : 0 < t) (hi : t < 1.5) : bending t 1 < 1 := by
  unfold bending
  nlinarith only [mul_pos lo (sub_pos.mpr hi)]

/-- At exterior cell tilt sqrt(2)/4 the entire wide radial bracket has
a negative resonant magnetic and surface margin with the corrected trial. -/
theorem second_tilt_negative {A z μ t : ℝ} (lo : 0.68 ≤ A) (hi : A ≤ 0.70)
    (perm : 1.256e-6 ≤ μ) (tilt : t = A ^ 2 / 8)
    (stress : z ^ 2 * (1 + t) = 25 + 2 * μ * 480652.9902) :
    25 * bending t 1 - z ^ 2 < -0.05 := by
  have a₀ : 0 ≤ A := by linarith
  have sq := mul_self_le_mul_self a₀ hi
  have t₀ : 0 ≤ t := by rw [tilt]; positivity
  have t₁ : t ≤ 0.06125 := by nlinarith only [tilt, sq]
  have poly : (1 + t) * bending t 1 ≤ 1 + 3*t/4 := by
    unfold bending
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2*t by linarith)]
  by_contra! fail
  have h := mul_le_mul_of_nonneg_right fail (show 0 ≤ 1 + t by linarith)
  nlinarith only [poly, h, t₁, perm, stress]

/-- At the four-metre scale, the second tilt's negative energy coefficient
has magnitude greater than 0.001 T²/m. -/
theorem second_margin {A diff : ℝ} (lo : 0.68 ≤ A) (negative : diff < -0.05) :
    4 * A / 128 * diff < -0.001 := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) (show diff ≤ 0 by linarith)
  nlinarith only [h, negative]

/-- If the upper trial energy converges uniformly for all liners admitting
the fixed collar, the strict limiting trial excludes their nonnegative energy. -/
theorem fixed_gap_sign {ι L : Type*} {f : Filter ι} {bound : ι → ℝ} {limit : ℝ}
    {energy : ι → L → ℝ} {fits : ι → L → Prop}
    (converges : Tendsto bound f (𝓝 limit)) (negative : limit < -0.001)
    (trial : ∀ i l, fits i l → energy i l ≤ bound i) :
    ∀ᶠ i in f, ∀ l, fits i l → energy i l < -0.001 := by
  filter_upwards [converges.eventually_lt_const negative] with i hi
  exact fun l hl => (trial i l hl).trans_lt hi

/-- A third quadratic-irrational tilt of inverse square six gives positive
energy for every member of the trial family and satisfies the N-318 limiting
compression inequality throughout the wide radial bracket. -/
theorem third_tilt {A z v μ t : ℝ} (lo : 0.68 ≤ A) (hi : A ≤ 0.70)
    (perm : 1.256e-6 ≤ μ) (cap : μ ≤ 1.257e-6) (tilt : t = A ^ 2 / 6)
    (stress : z ^ 2 * (1 + t) = 25 + 2 * μ * 480652.9902) (azimuth : v ^ 2 = t * z ^ 2) :
    24.2 < z ^ 2 ∧ z ^ 2 < 24.34 ∧ v ^ 2 < 2 ∧
    v ^ 2 < 2 * (5/3 : ℝ) * μ * 480652.9902 ∧
    ∀ b, 0.14 < 25 * bending t b - z ^ 2 := by
  have a₀ : 0 ≤ A := by linarith
  have al := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 0.68) lo
  have ah := mul_self_le_mul_self a₀ hi
  have tl : 0.077 ≤ t := by nlinarith only [tilt, al]
  have th : t ≤ 0.082 := by nlinarith only [tilt, ah]
  have tz : 0 ≤ t := by linarith
  have den : 0 ≤ 1 + t := by linarith
  have zl : 24.2 < z ^ 2 := by
    by_contra! fail
    have h := mul_le_mul_of_nonneg_right fail den
    nlinarith only [h, th, perm, stress]
  have zh : z ^ 2 < 24.34 := by
    by_contra! fail
    have h := mul_le_mul_of_nonneg_right fail den
    nlinarith only [h, tl, cap, stress]
  have vh : v ^ 2 < 2 := by
    have h := mul_le_mul_of_nonneg_left zh.le tz
    nlinarith only [h, th, azimuth]
  refine ⟨zl, zh, vh, by linarith, ?_⟩
  intro b
  linarith only [family_lower tz b, th, zh]

end PlasmaLean.Design.HelicalTrialTilt
