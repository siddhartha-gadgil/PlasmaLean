module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import PlasmaLean.Theory.Stability.ThinSheetStability
public import Mathlib.Tactic

/-!
# Prescribed pressure at a fixed magnetic guide on a repeated circular limit

At fixed squared strength `s` and inverse squared radius `q`, positive
longitudinal momentum is `sqrt (s - q * I^2)`. The two distinct twists are
the energy-shell action derivative and the spatial shear in the vacuum.
The companion note supplies the geometric persistence and the physical model.
-/

public section
noncomputable section
namespace PlasmaLean.Design.FixedGuideTiltedSheet

open Filter
open scoped Topology

/-- Energy-shell longitudinal momentum differentiated on its positive branch. -/
theorem axial_derivative (s q I : ℝ) (h : 0 < s - q * I ^ 2) :
    HasDerivAt (fun x : ℝ => Real.sqrt (s - q * x ^ 2))
      (-(q * I) / Real.sqrt (s - q * I ^ 2)) I := by
  have hpoly : HasDerivAt (fun x : ℝ => s - q * x ^ 2) (0 - q * (2 * I)) I := by
    simpa [Pi.sub_def] using (hasDerivAt_const I s).sub (((hasDerivAt_id I).fun_pow 2).const_mul q)
  convert hpoly.sqrt h.ne' using 1
  ring

/-- The derivative of the positive-time reduced Hamiltonian is the
meridional advance per axial radian or unit length in normalized coordinates. -/
theorem reduced_hamiltonian_derivative (s q I : ℝ) (h : 0 < s - q * I ^ 2) :
    HasDerivAt (fun x : ℝ => -Real.sqrt (s - q * x ^ 2))
      (q * I / Real.sqrt (s - q * I ^ 2)) I := by
  convert (axial_derivative s q I h).neg using 1
  ring

/-- Exact isoenergetic twist of the limiting one-cell section map, divided
by its positive cell length. -/
theorem action_twist (s q I : ℝ) (h : 0 < s - q * I ^ 2) :
    HasDerivAt (fun x : ℝ => q * x / Real.sqrt (s - q * x ^ 2))
      (q * s / (Real.sqrt (s - q * I ^ 2)) ^ 3) I := by
  have hn : HasDerivAt (fun x : ℝ => q * x) q I := by simpa using (hasDerivAt_id I).const_mul q
  have hz := (Real.sqrt_pos.mpr h).ne'
  have hd := hn.fun_div (axial_derivative s q I h) hz
  convert hd using 1
  field_simp [hz]
  linear_combination -q * (Real.sq_sqrt h.le)

/-- The screw vacuum's angular slope changes with physical radius, even
when its surface Hamiltonian was solved at a prescribed energy. -/
theorem vacuum_shear (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => k / x ^ 2) (-2 * k / r ^ 3) r := by
  have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id r).fun_pow 2
  have hd := (hasDerivAt_const r k).fun_div hpow (pow_ne_zero 2 hr)
  convert hd using 1
  field_simp [hr]
  ring

/-- Choose the positive axial and meridional components at any prescribed
squared strength and target section rotation. -/
theorem cylinder_components {s r a : ℝ} (hs : 0 < s) (hr : 0 < r) (ha : 0 < a) :
    ∃ z v : ℝ, 0 < z ∧ 0 < v ∧ z ^ 2 + v ^ 2 = s ∧
      v / (a * z) = r ∧ v ^ 2 = s * (a * r) ^ 2 / (1 + (a * r) ^ 2) := by
  let z := Real.sqrt (s / (1 + (a * r) ^ 2))
  have hz : 0 < z := by dsimp [z]; positivity
  have hden : 0 < 1 + (a * r) ^ 2 := by positivity
  have hzsq : z ^ 2 = s / (1 + (a * r) ^ 2) := Real.sq_sqrt (by positivity)
  refine ⟨z, (a * r) * z, hz, by positivity, ?_, ?_, ?_⟩
  · rw [mul_pow, hzsq]
    field_simp
  · field_simp
  · rw [mul_pow, hzsq]
    ring

/-- Surface compression beats the signed vacuum curvature term for all
sufficiently close fixed-cell geometries if the limiting screw has a margin.
The three inputs are area/volume, mean squared invariant density (normalized
to mean one), and the supremum of the adverse stress derivative. -/
theorem eventually_compressive {ι : Type*} {l : Filter ι}
    {ratio density cost : ι → ℝ} {γ P a μ v : ℝ}
    (ha : 0 < a) (hμ : 0 < μ) (h : v ^ 2 < 2 * γ * μ * P)
    (hR : Tendsto ratio l (𝓝 (2 / a))) (hρ : Tendsto density l (𝓝 1))
    (hQ : Tendsto cost l (𝓝 (v ^ 2 / (μ * a)))) :
    ∀ᶠ i in l, cost i * density i < γ * P * ratio i := by
  have hlim : v ^ 2 / (μ * a) * 1 < γ * P * (2 / a) := by
    field_simp
    linarith
  exact (hQ.mul hρ).eventually_lt ((tendsto_const_nhds (x := γ * P)).mul hR) hlim

/-- Nominal exterior field strength and strict thin-wall compression margin
for cell frequency squared 1/32 across the whole original outer radial bracket. -/
theorem nominal_components {A μ S v : ℝ}
    (ha : 33 / 64 ≤ A) (hb : A ≤ 17 / 32)
    (hμ : 1.256e-6 ≤ μ) (hμ' : μ ≤ 1.257e-6)
    (hS : S ^ 2 = 25 + 2 * μ * 480652.9902) (hSpos : 0 < S)
    (hv : v ^ 2 * (32 + A ^ 2) = S ^ 2 * A ^ 2) (hvpos : 0 < v) :
    5.119 < S ∧ S < 5.12 ∧ 0.46 < v ∧ v < 0.48 ∧
      1.77 < 2 * (5 / 3) * μ * 480652.9902 - v ^ 2 := by
  have ha0 : (0 : ℝ) ≤ 33 / 64 := by norm_num
  have alo := mul_self_le_mul_self ha0 ha
  have ahi := mul_self_le_mul_self (ha0.trans ha) hb
  have hslo : 26.207 < S ^ 2 := by linarith
  have hshi : S ^ 2 < 26.209 := by linarith
  have hlo := mul_le_mul_of_nonneg_right hslo.le (sq_nonneg A)
  have hhi := mul_le_mul_of_nonneg_right hshi.le (sq_nonneg A)
  have vlow : 0.46 ^ 2 < v ^ 2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 32 + A ^ 2)
    nlinarith only [this, hv, hlo, alo]
  have vhigh : v ^ 2 < 0.48 ^ 2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 32 + A ^ 2)
    nlinarith only [this, hv, hhi, ahi]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  linarith

/-- The existing packet's upper outer endpoint leaves room for a third
quadratic-irrational full-device winding strictly outside the second mark. -/
theorem third_mark_room :
    Real.sqrt 2 / 2 < Real.sqrt 3 / 2 ∧
      Real.sqrt 3 / 2 < (128689114725 : ℝ) / 2 ^ 37 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor <;> nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]

/-- The vacuum-side toroidal current per metre of the template length unit
in the limiting cylinder, over both admissible interface placements. -/
theorem nominal_current_per_scale {A v μ : ℝ} (ha : 33 / 64 ≤ A) (hb : A ≤ 17 / 32)
    (hv : 0.46 < v) (hv' : v < 0.48) (hμ : 1.256e-6 ≤ μ) (hμ' : μ ≤ 1.257e-6) :
    1.18e6 < 2 * Real.pi * A * v / μ ∧ 2 * Real.pi * A * v / μ < 1.29e6 := by
  have hp : 0 < μ := by linarith
  have hA : 0 ≤ A := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hl : 2 * (3.14 : ℝ) * (33 / 64) * 0.46 ≤ 2 * Real.pi * A * v := by
    gcongr
    exact Real.pi_gt_d2.le
  have hh : 2 * Real.pi * A * v ≤ 2 * (3.15 : ℝ) * (17 / 32) * 0.48 := by
    gcongr
    exact Real.pi_lt_d2.le
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith)⟩

end PlasmaLean.Design.FixedGuideTiltedSheet
