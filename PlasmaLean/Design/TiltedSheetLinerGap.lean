module

public import PlasmaLean.Design.FixedGuideTiltedSheet
public import PlasmaLean.Design.ThermalSheetFirstContact

/-!
# Clearance, ideal kink energy and local thermal first contact

The physical trial is a transverse translation rotating once per exterior helical
turn. Energies below are twice the ideal second variation times permeability,
divided by the squared normal-displacement integral. The accompanying manuscript
constructs the trial in curved cells, including its linked vacuum fluxes.
-/

public section
noncomputable section
namespace PlasmaLean.Design.TiltedSheetLinerGap

open Filter
open scoped Topology
open PlasmaLean.Contract

/-- Exterior resonance cancels normal vacuum forcing. Its remaining rigid-trial
energy has the sign of the difference of the squared axial fields. -/
theorem resonant_energy (a k guide axial : ℝ) (ha : a ≠ 0) :
    a * guide ^ 2 * k ^ 2 - (a * axial * k) ^ 2 / a =
      a * k ^ 2 * (guide ^ 2 - axial ^ 2) := by
  field_simp

/-- The physical four-metre wide core has an axial field excess at the
nominal exterior frequency. The result is uniform in the selected radius. -/
theorem nominal_axial_excess {A z μ : ℝ} (lo : 0.68 ≤ A) (hi : A ≤ 0.70)
    (perm : 1.256e-6 ≤ μ)
    (trace : z ^ 2 * (1 + A ^ 2 / 32) = 25 + 2 * μ * 480652.9902) :
    25.81 < z ^ 2 := by
  have hA := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 0.70 + A by linarith)
  by_contra! fail
  have h := mul_le_mul_of_nonneg_right fail (show 0 ≤ 1 + A ^ 2 / 32 by positivity)
  nlinarith only [h, trace, perm, hA]

/-- In SI units the limiting trial is negative with a margin exceeding
0.0043 T²/m. Here k² = (1/32)/4² and a = 4A. -/
theorem nominal_margin {A z : ℝ} (lo : 0.68 ≤ A) (hz : 25.81 < z ^ 2) :
    A / 128 * (25 - z ^ 2) < -0.0043 := by
  nlinarith only [lo, hz, mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hz.le)]

/-- A liner-independent upper bound tending to the cylinder energy excludes
every wall containing the chosen fixed collar, eventually along the family. -/
theorem fixed_clearance_unstable {ι L : Type*} {f : Filter ι} {bound : ι → ℝ}
    {limit : ℝ} {energy : ι → L → ℝ} {fits : ι → L → Prop}
    (converges : Tendsto bound f (𝓝 limit)) (margin : limit < -0.0043)
    (trial : ∀ i l, fits i l → energy i l ≤ bound i) :
    ∀ᶠ i in f, ∀ l, fits i l → energy i l < -0.004 := by
  filter_upwards [converges.eventually_lt_const (show limit < -0.004 by linarith)] with i hi
  exact fun l hl => (trial i l hl).trans_lt hi

/-- Under the ideal static mass normalization, the negative trial bounds the
supremum of squared growth rates. All energies and inertias use the same trace. -/
theorem growth_rate {energy inertia μ rateSq : ℝ} (margin : energy < -0.004)
    (hμ : 0 < μ) (hμCap : μ ≤ 1.257e-6)
    (hI : 0 < inertia) (hICap : inertia ≤ 3 * 4.4e-7)
    (rayleigh : -energy ≤ μ * inertia * rateSq) : (48000 : ℝ) ^ 2 < rateSq := by
  by_contra! h
  have hi := mul_le_mul hμCap hICap hI.le (by norm_num)
  have hb := mul_le_mul_of_nonneg_left h (mul_pos hμ hI).le
  nlinarith only [margin, rayleigh, hb, hi]

/-- A local standoff bound only uses an eight-millimetre neighborhood of
the closest point. The rest of the wall may be much farther away. -/
theorem local_standoff {g : ℝ} (lip : g ≤ 5e-6 + 0.004 * 0.008) :
    g < 40e-6 := by linarith

/-- A six-millimetre birth disk and an eight-millimetre collection disk,
including metric distortion and the liner graph's area, suffice for the
same incidence argument as on an entire close wall. -/
theorem patch_area {birth liner : ℝ} (hb : 0.99 * Real.pi * 0.006 ^ 2 ≤ birth)
    (hl : liner ≤ 1.01 * (1.01 * Real.pi * 0.008 ^ 2)) :
    liner ≤ 2 * birth := by nlinarith only [hb, hl, Real.pi_pos]

/-- Exclude the conjunction on both sides of a physical clearance threshold.
Here stability ranges over full-device ideal perturbations. -/
theorem exclusion_by_clearance {s : PulseSpec} {h : PulseHistory s.duration}
    {stable : Prop} {gap threshold : ℝ}
    (far : threshold ≤ gap → ¬ stable)
    (near : gap < threshold → ¬ FinitePulsePerformance s h) :
    ¬ (stable ∧ FinitePulsePerformance s h) := by
  rintro ⟨hs, hp⟩
  rcases lt_or_ge gap threshold with close | wide
  · exact near close hp
  · exact far wide hs

/-- A solution with the single increasing scalar kinetic potential requires
an exterior axial field higher than the guide, exactly the sign selected by
the rigid helical instability. -/
theorem pedestal_trial_sign {a k guide axial jump slope : ℝ} (ha : 0 < a)
    (hk : k ≠ 0) (hg : 0 < guide) (hd : 0 < jump) (hs : 0 < slope)
    (projects : jump * slope = guide * (axial - guide)) :
    a * k ^ 2 * (guide ^ 2 - axial ^ 2) < 0 := by
  have h : 0 < guide * (axial - guide) := projects ▸ mul_pos hd hs
  have hz := (mul_pos_iff_of_pos_left hg).mp h
  have hsq := mul_pos hz (show 0 < axial + guide by linarith)
  exact mul_neg_of_pos_of_neg (mul_pos ha (sq_pos_of_ne_zero hk)) (by nlinarith)

/-- A second quadratic-irrational tilt, sqrt(2)/4 per cell, reverses the
rigid resonant sign and still has the positive compression margin of N-318. -/
theorem alternative_tilt {A z v μ : ℝ} (lo : 0.68 ≤ A) (hi : A ≤ 0.70)
    (hμ : 1.256e-6 ≤ μ) (cap : μ ≤ 1.257e-6)
    (stress : z ^ 2 + v ^ 2 = 25 + 2 * μ * 480652.9902)
    (tilt : v ^ 2 = A ^ 2 / 8 * z ^ 2) :
    z ^ 2 < 25 ∧ v ^ 2 < 2 * (5/3 : ℝ) * μ * 480652.9902 := by
  have upper := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 0.70 + A by linarith)
  have lower := mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ A + 0.68 by linarith)
  constructor
  · by_contra! hz
    have h := mul_le_mul_of_nonneg_right hz (sq_nonneg A)
    nlinarith only [h, lower, cap, stress, tilt]
  · have hzs : z ^ 2 ≤ 26.21 := by nlinarith only [stress, cap, sq_nonneg v]
    have h := mul_le_mul_of_nonneg_left hzs (sq_nonneg A)
    nlinarith only [h, upper, tilt, hμ]

end PlasmaLean.Design.TiltedSheetLinerGap
