/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic
public import PlasmaLean.Theory.Kinetic.WallFirstFlight

/-!
# Size and field-production bounds for a repeated toroidal wall

The volume cap uses an enclosing round torus. The magnetic energy floor uses
the specified circulation on each circular longitude of an inscribed bore.
The manuscript supplies the Euclidean geometry and a compact Maxwell test form.
-/

public section
namespace PlasmaLean.Design.ShapedWallCoilScale

open MeasureTheory

/-- Variance on the normalized angular measure controls the azimuthal period. -/
theorem square_mean_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {f : X → ℝ} (hf : Integrable f ν)
    (h₂ : Integrable (fun x => f x ^ 2) ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  let m := ∫ x, f x ∂ν
  have ha : 0 ≤ ∫ x, f x ^ 2 - 2 * m * f x + m ^ 2 ∂ν := by
    apply integral_nonneg
    intro x
    change 0 ≤ f x ^ 2 - 2 * m * f x + m ^ 2
    nlinarith only [sq_nonneg (f x - m)]
  have hprod : Integrable (fun x => 2 * m * f x) ν := hf.const_mul (2 * m)
  have hdiff : Integrable (fun x => f x ^ 2 - 2 * m * f x) ν := h₂.sub hprod
  rw [integral_add hdiff (integrable_const (m ^ 2)), integral_sub h₂ hprod,
    integral_const_mul, integral_const] at ha
  have hu : ν.real Set.univ = 1 := by simp [Measure.real]
  rw [hu, one_smul] at ha
  dsimp [m] at ha
  linarith only [ha]

/-- Reflection across the centre of a meridian disk bounds its inverse radius. -/
theorem paired_inverse_radius {R x : ℝ} (hp : 0 < R + x) (hm : 0 < R - x) :
    2 / R ≤ 1 / (R + x) + 1 / (R - x) := by
  have hR : 0 < R := by linarith only [hp, hm]
  field_simp [hp, hm, hR]
  nlinarith only [sq_nonneg x]

/-- A radius-limited device inside a full circular bore envelope, with fixed
repeats and bounded fresh fuel per unit volume. Injected fuel is a separate input. -/
theorem finite_fuel {R N k density volume injected events q released : ℝ}
    (hn : 0 < N) (hd : 0 ≤ density) (hq : 0 ≤ q)
    (hv : volume ≤ 2 * Real.pi ^ 2 * R * (k * R / N) ^ 2)
    (he : events ≤ density * volume + injected) (hr : released ≤ q * events) :
    released ≤ q * (density * (2 * Real.pi ^ 2 * k ^ 2 * R ^ 3 / N ^ 2) + injected) := by
  have hh := (mul_le_mul_of_nonneg_left hv hd)
  calc
    released ≤ q * events := hr
    _ ≤ q * (density * (2 * Real.pi ^ 2 * R * (k * R / N) ^ 2) + injected) :=
      mul_le_mul_of_nonneg_left (he.trans (add_le_add_left hh _)) hq
    _ = _ := by field_simp [hn.ne']

/-- A 10 metre major-radius cap, N-229 repeat floor, unreplenished charge of
5e19 pairs per cubic metre, and 18 MeV credit per event give less than 13 µJ. -/
theorem ten_metre_pulse {R N released : ℝ} (hR : 0 ≤ R) (hRmax : R ≤ 10)
    (hN : 1013916310 ≤ N)
    (h : released ≤ (18 * 10 ^ 6 * 1.602176634e-19) *
      (5e19 * (2 * Real.pi ^ 2 * 2.1536 ^ 2 * R ^ 3 / N ^ 2))) :
    released < 13e-6 := by
  have nh : 0 < N := by linarith
  have hc : 2 * Real.pi ^ 2 * 2.1536 ^ 2 * R ^ 3 / N ^ 2 ≤
      2 * (3.1416:ℝ) ^ 2 * 2.1536 ^ 2 * 10 ^ 3 / 1013916310 ^ 2 := by
    gcongr
    exact Real.pi_lt_d4.le
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 5e19))
    (by norm_num : (0:ℝ) ≤ 18 * 10 ^ 6 * 1.602176634e-19)
  linarith only [h, this]

/-- The common-period bore energy at four-metre scale exceeds 3.44 EJ. -/
theorem four_metre_bore {R a μ energy : ℝ} (hR : 4055665240 ≤ R)
    (ha : 2.08 ≤ a) (hμ : 0 < μ) (hμmax : μ ≤ 1.25664e-6)
    (h : Real.pi ^ 2 * R * a ^ 2 * 5 ^ 2 / μ ≤ energy) : 3.44e18 < energy := by
  have hh : (3.14:ℝ) ^ 2 * 4055665240 * 2.08 ^ 2 * 5 ^ 2 / 1.25664e-6 ≤
      Real.pi ^ 2 * R * a ^ 2 * 5 ^ 2 / μ := by
    gcongr
    exact Real.pi_gt_d2.le
  linarith only [hh, h]

/-- Signed winding cancellation cannot reduce the total current times wire
length below the required linked ampere-turns times one bore circumference. -/
theorem winding_current_length {ι : Type*} (s : Finset ι) (link I length : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hl : ∀ i ∈ s, 2 * Real.pi * a * |link i| ≤ length i) :
    2 * Real.pi * a * |∑ i ∈ s, link i * I i| ≤ ∑ i ∈ s, length i * |I i| := by
  calc
    _ ≤ 2 * Real.pi * a * (∑ i ∈ s, |link i * I i|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ i ∈ s, (2 * Real.pi * a * |link i|) * |I i| := by
      simp only [Finset.mul_sum, abs_mul, mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hl i hi) (abs_nonneg _)

/-- Time-integrated Maxwell–Ampère gives a lower current budget when the
endpoint electric pairing is bounded. Time and gap are strictly positive. -/
theorem finite_maxwell_current {source Jtime endpoint cap T a : ℝ}
    (ht : 0 < T) (ha : 0 < a)
    (hweak : source * T ≤ Jtime / a + endpoint) (he : endpoint ≤ cap) :
    a * (source - cap / T) ≤ Jtime / T := by
  apply (le_div_iff₀ ht).2
  have hJ := (le_div_iff₀ ha).mp (show source * T - cap ≤ Jtime / a by linarith)
  calc
    a * (source - cap / T) * T = (source * T - cap) * a := by field_simp
    _ ≤ Jtime := hJ

/-- Compare a local horizontal radial projection to the true cylindrical radius.
Here p is the initial cylindrical radius plus that projection and w is the
tangential component of the Cartesian displacement. -/
theorem radial_projection_error {p w r : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hs : r ^ 2 = p ^ 2 + w ^ 2) : 0 ≤ r - p ∧ r - p ≤ w ^ 2 / (2 * p) := by
  have hd : 0 ≤ r - p := by
    by_contra! h
    have hprod := mul_neg_of_neg_of_pos h (show 0 < r + p by linarith)
    nlinarith only [hprod, hs, sq_nonneg w]
  refine ⟨hd, (le_div_iff₀ (show 0 < 2 * p by positivity)).2 ?_⟩
  nlinarith only [hs, sq_nonneg (r - p)]

/-- A projected orbit cannot stay within the proposed transverse width for a
full free flight if the initial direction exceeds the force and curvature costs. -/
theorem projected_flight_exits {T A L cone electric magnetic width geometry : ℝ}
    {depth v acc : ℝ → ℝ} (ht : 0 ≤ T) (hL : 0 < L)
    (cd : ContinuousOn depth (Set.Icc 0 T)) (cv : ContinuousOn v (Set.Icc 0 T))
    (dd : ∀ s ∈ Set.Ioo 0 T, HasDerivAt depth (v s) s)
    (dv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt v (acc s) s)
    (ha : ∀ s ∈ Set.Ioo 0 T, -A ≤ acc s)
    (hdir : cone * L ≤ v 0 * T) (hforce : A * T ^ 2 ≤ (electric + magnetic * (1 + electric)) * L)
    (room : width + geometry < cone - (electric + magnetic * (1 + electric)) / 2) :
    depth 0 + (width + geometry) * L < depth T := by
  have h := PlasmaLean.Kinetic.WallFirstFlight.depth_lower_of_acceleration
    cd cv dd dv ha (show T ∈ Set.Icc 0 T from ⟨ht, le_rfl⟩)
  linarith only [h, hdir, hforce, mul_lt_mul_of_pos_right room hL]

/-- Numerical escape reserves for the 10 m all-species and the 100 km fuel-ion
examples. The small geometry term accounts for the circular reference axis. -/
theorem first_flight_reserves :
    (0.071 + 1e-6 : ℝ) < 0.1 - (0.016 + 0.031 * (1 + 0.016)) / 2 ∧
    (0.425 + 1e-6 : ℝ) < 0.85 - (0.0051 + 0.81 * (1 + 0.0051)) / 2 := by norm_num

/-- Normalize a species initially to mass one and energy in keV. The low-energy
complement has energy at most 0.024 keV per initial particle. The angular cone
carries the same fraction of the remaining initial energy by isotropy. -/
theorem first_impact_fractions {angle low contact W Wall : ℝ}
    (hang : 0.994 ≤ angle) (hlow : low ≤ 0.024) (hW : 15 ≤ W)
    (hn : angle * (1 - low) ≤ contact) (he : angle * (W - 0.024) - 0.031 ≤ Wall) :
    0.97 < contact ∧ 0.99 * W < Wall := by
  have hnum := mul_nonneg (sub_nonneg.mpr hang) (show 0 ≤ 1 - low by linarith)
  have henergy := mul_nonneg (sub_nonneg.mpr hang) (show 0 ≤ W - 0.024 by linarith)
  constructor <;> nlinarith only [hn, he, hnum, henergy, hlow, hW]

/-- For the wider ion orbit cone the corresponding first-hit fractions still
exceed one half, both by number and by energy. -/
theorem hundred_km_ion_fractions {angle low contact W Wall : ℝ}
    (hang : 0.526 ≤ angle) (hlow : low ≤ 0.024) (hW : 15 ≤ W)
    (hn : angle * (1 - low) ≤ contact) (he : angle * (W - 0.024) - 0.011 ≤ Wall) :
    0.51 < contact ∧ 0.52 * W < Wall := by
  have hnum := mul_nonneg (sub_nonneg.mpr hang) (show 0 ≤ 1 - low by linarith)
  have henergy := mul_nonneg (sub_nonneg.mpr hang) (show 0 ≤ W - 0.024 by linarith)
  constructor <;> nlinarith only [hn, he, hnum, henergy, hlow, hW]

end PlasmaLean.Design.ShapedWallCoilScale
