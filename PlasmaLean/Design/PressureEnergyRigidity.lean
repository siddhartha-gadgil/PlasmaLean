/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.WallVirial
public import Mathlib.Tactic

/-!
# Pressure energy at fixed adiabatic moment and magnetic cut flux

On normalized volume let `t` be the nonnegative fifth root of the pressure
divided by its uniform reference value. Monatomic adiabatic transport fixes
the mean of `t³`. The fifth-power remainder bounds the pressure variation in
the full virial, including profiles that cross the uniform reference level.
The last results give a conditional SI floor from the compact bore stress test.
-/

public section
namespace PlasmaLean.Design.PressureEnergyRigidity

open MeasureTheory PlasmaLean.Equilibrium.WallVirial

/-- Full wall work and internal-plus-magnetic energy separate the magnetic
energy excess, except at the critical adiabatic exponent `γ = 4/3`. -/
theorem magnetic_energy_from_work {γ internal magnetic energy work : ℝ}
    (he : energy = internal + magnetic) (hw : work = 3 * (γ - 1) * internal + magnetic) :
    (3 * γ - 4) * magnetic = 3 * (γ - 1) * energy - work := by
  rw [he, hw]
  ring

/-- The actual monatomic energy difference and the two full stress tests
determine the field distance, with no sign or entropy assumption on pressure. -/
theorem field_distance_from_energy_work {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
    {μ energy : ℝ} {p q : Y → ℝ} {B H : Y → Vec3} {W V : Fin 3 → Fin 3 → ℝ}
    (hB : AffineBalance m μ p B W) (hH : AffineBalance m μ q H V)
    (orth : (∫ y, (B y - H y) ⬝ᵥ H y ∂m) = 0)
    (he : 2 * μ * energy = 3 * μ * (∫ y, p y - q y ∂m) +
      (∫ y, squareStrength (B y) ∂m) - (∫ y, squareStrength (H y) ∂m)) :
    (∫ y, squareStrength (B y - H y) ∂m) =
      4 * μ * energy - 2 * μ * ((W 0 0 + W 1 1 + W 2 2) - (V 0 0 + V 1 1 + V 2 2)) := by
  linarith only [full_comparison hB hH, full_orthogonal_comparison hB hH orth, he]

/-- Exact field rigidity for equal energy and equal full-dilation wall work, even with
both positive and negative pressure deviations from the reference. -/
theorem same_energy_same_wall_field {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
    {μ : ℝ} {p q : Y → ℝ} {B H : Y → Vec3} {W V : Fin 3 → Fin 3 → ℝ}
    (hB : AffineBalance m μ p B W) (hH : AffineBalance m μ q H V)
    (sameWork : W 0 0 + W 1 1 + W 2 2 = V 0 0 + V 1 1 + V 2 2)
    (orth : (∫ y, (B y - H y) ⬝ᵥ H y ∂m) = 0)
    (he : 0 = 3 * μ * (∫ y, p y - q y ∂m) +
      (∫ y, squareStrength (B y) ∂m) - (∫ y, squareStrength (H y) ∂m)) :
    B =ᵐ[m] H := by
  have h := field_distance_from_energy_work (energy := 0) hB hH orth (by simpa using he)
  simp only [sameWork, mul_zero, sub_self] at h
  have hL (i : Fin 3) : Integrable (fun y => ((B y - H y) i) ^ 2) m :=
    ((hB.field i).sub (hH.field i)).integrable_sq
  have hi : Integrable (fun y => squareStrength (B y - H y)) m := ((hL 0).add (hL 1)).add (hL 2)
  have hz := (integral_eq_zero_iff_of_nonneg (fun y => show 0 ≤ squareStrength (B y - H y) by
    unfold squareStrength; positivity) hi).mp h
  filter_upwards [hz] with y hy
  have hd : (B y 0 - H y 0) ^ 2 + (B y 1 - H y 1) ^ 2 + (B y 2 - H y 2) ^ 2 = 0 := hy
  funext i
  fin_cases i <;> dsimp <;>
    nlinarith only [hd, sq_nonneg (B y 0 - H y 0), sq_nonneg (B y 1 - H y 1),
      sq_nonneg (B y 2 - H y 2)]

/-- Exact polynomial remainder for a monatomic ideal gas. -/
theorem quintic_remainder (t : ℝ) :
    3 * t ^ 5 - 5 * t ^ 3 + 2 = (t - 1) ^ 2 * (3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) := by
  ring

theorem quintic_gap {t : ℝ} (ht : 0 ≤ t) :
    2 * (t - 1) ^ 2 ≤ 3 * t ^ 5 - 5 * t ^ 3 + 2 := by
  rw [quintic_remainder]
  nlinarith only [mul_nonneg (sq_nonneg (t - 1)) (show 0 ≤ 3 * t ^ 3 + 6 * t ^ 2 + 4 * t by
    positivity)]

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

/-- A finite-amplitude integral estimate with no upper or positive lower pressure bound. -/
theorem integrated_pressure_gap {t : X → ℝ} (ht : ∀ᵐ x ∂ν, 0 ≤ t x)
    (h₃ : Integrable (fun x => t x ^ 3) ν) (h₅ : Integrable (fun x => t x ^ 5) ν)
    (h₂ : Integrable (fun x => (t x - 1) ^ 2) ν) (frozen : (∫ x, t x ^ 3 ∂ν) = 1) :
    2 * (∫ x, (t x - 1) ^ 2 ∂ν) ≤ 3 * ((∫ x, t x ^ 5 ∂ν) - 1) := by
  have h := integral_mono_ae (h₂.const_mul 2)
    (((h₅.const_mul 3).sub (h₃.const_mul 5)).add (integrable_const 2)) (ht.mono fun _ hx =>
      quintic_gap hx)
  simp only [Pi.add_apply, Pi.sub_apply] at h
  have hsub : Integrable (fun x => 3 * t x ^ 5 - 5 * t x ^ 3) ν :=
    (h₅.const_mul 3).sub (h₃.const_mul 5)
  rw [integral_add hsub (integrable_const 2),
    integral_sub (h₅.const_mul 3) (h₃.const_mul 5)] at h
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, frozen] at h
  linarith

/-- The coercive part of the internal-plus-magnetic energy excess, per unit volume.
The nonnegative magnetic excess is the Hodge square at fixed cut flux. -/
theorem energy_floor {t : X → ℝ} {p₀ magnetic : ℝ} (hp : 0 ≤ p₀)
    (ht : ∀ᵐ x ∂ν, 0 ≤ t x) (h₃ : Integrable (fun x => t x ^ 3) ν)
    (h₅ : Integrable (fun x => t x ^ 5) ν) (h₂ : Integrable (fun x => (t x - 1) ^ 2) ν)
    (frozen : (∫ x, t x ^ 3 ∂ν) = 1) :
    p₀ * (∫ x, (t x - 1) ^ 2 ∂ν) + magnetic ≤
      (3 / 2) * p₀ * ((∫ x, t x ^ 5 ∂ν) - 1) + magnetic := by
  nlinarith only [mul_le_mul_of_nonneg_left (integrated_pressure_gap ht h₃ h₅ h₂ frozen) hp]

/-- With matched wall moments and harmonic orthogonality, equality of the frozen
adiabatic moment forces uniform pressure and the actual reference magnetic field. -/
theorem matched_wall_rigidity {t : X → ℝ} {p₀ μ : ℝ} {B H : X → Vec3}
    {W : Fin 3 → Fin 3 → ℝ} (hμ : 0 < μ) (hp : 0 < p₀)
    (hB : AffineBalance ν μ (fun x => p₀ * t x ^ 5) B W)
    (hH : AffineBalance ν μ (fun _ => p₀) H W)
    (orth : (∫ x, (B x - H x) ⬝ᵥ H x ∂ν) = 0)
    (ht : ∀ᵐ x ∂ν, 0 ≤ t x) (h₃ : Integrable (fun x => t x ^ 3) ν)
    (h₅ : Integrable (fun x => t x ^ 5) ν) (h₂ : Integrable (fun x => (t x - 1) ^ 2) ν)
    (frozen : (∫ x, t x ^ 3 ∂ν) = 1) : (∀ᵐ x ∂ν, t x = 1) ∧ B =ᵐ[ν] H := by
  have h := full_orthogonal_comparison hB hH orth
  rw [sub_self, mul_zero, integral_sub hB.pressure hH.pressure, integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  have hd : 0 ≤ ∫ x, squareStrength (B x - H x) ∂ν :=
    integral_nonneg fun _ => by unfold squareStrength; positivity
  have hm : (∫ x, t x ^ 5 ∂ν) ≤ 1 := by
    by_contra! hl
    have h₁ : 0 < p₀ * ((∫ x, t x ^ 5 ∂ν) - 1) := mul_pos hp (sub_pos.mpr hl)
    nlinarith only [h, hd, mul_pos (show 0 < 6 * μ by positivity) h₁]
  have gap := integrated_pressure_gap ht h₃ h₅ h₂ frozen
  have he : (∫ x, (t x - 1) ^ 2 ∂ν) = 0 := by
    linarith only [hm, gap, integral_nonneg (μ := ν) (fun x => sq_nonneg (t x - 1))]
  have heq : ∀ᵐ x ∂ν, t x = 1 :=
    ((integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (t x - 1)) h₂).mp he).mono
      fun _ hx => sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  exact ⟨heq, (full_rigidity hB hH hμ (heq.mono fun _ hx => by simp [hx]) orth).2⟩

/-- The compact bore test gives a strict field-deviation floor once the proposed
smaller deviation fails its quadratic stress inequality. -/
theorem bore_field_floor {μ fraction contrast K H d δ : ℝ}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (test : 2 * μ * fraction * contrast ≤ K * (2 * H * δ + δ ^ 2))
    (fails : K * (2 * H * d + d ^ 2) < 2 * μ * fraction * contrast) : d < δ := by
  by_contra! h
  have hlin := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * H by positivity)
  have hsq : δ ^ 2 ≤ d ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hδ hd)]
  linarith only [test, fails, mul_le_mul_of_nonneg_left (add_le_add hlin hsq) hK]

/-- SI example. The hot to cold pressure gap is at least 320 kPa, the core/bore
area ratio is 16/81, and the field reference is at most 5.01 T RMS. -/
theorem nominal_bore_floor {μ contrast H δ : ℝ} (hμ : 0.00000125 ≤ μ)
    (hcontrast : 320000 ≤ contrast) (hH : 0 ≤ H) (hHmax : H ≤ 5.01) (hδ : 0 ≤ δ)
    (test : 2 * μ * (16 / 81) * contrast ≤ 1.000001 * (2 * H * δ + δ ^ 2)) :
    0.0157 < δ := by
  apply bore_field_floor (by norm_num) hH (by norm_num) hδ test
  have hprod := mul_le_mul hμ hcontrast (by norm_num : (0 : ℝ) ≤ 320000) (by linarith)
  nlinarith only [hHmax, hprod]

theorem nominal_energy_density {μ δ : ℝ} (hμ : 0 < μ) (hμmax : μ ≤ 0.00000126)
    (hδ : 0.0157 < δ) : 97 < δ ^ 2 / (2 * μ) := by
  apply (lt_div_iff₀ (by positivity : 0 < 2 * μ)).mpr
  nlinarith only [hμmax, mul_pos (sub_pos.mpr hδ) (show 0 < δ + 0.0157 by linarith)]

/-- The nominal four-metre minor scale with the known minimum repeat count
requires more than 100 TJ of extra magnetic energy under the bore hypotheses. -/
theorem four_metre_extra_energy {R πref M : ℝ} (hR : 4 * 1013916310 ≤ R)
    (hπ : 3.14 ≤ πref) (hM : 97 * (2 * πref ^ 2 * R * 3.6 ^ 2) < M) : 10 ^ 14 < M := by
  have hs : (3.14 : ℝ) ^ 2 ≤ πref ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hπ) (show 0 ≤ πref + 3.14 by linarith)]
  have hb := mul_le_mul hs hR (by norm_num : (0 : ℝ) ≤ 4 * 1013916310) (sq_nonneg πref)
  nlinarith only [hb, hM]

end PlasmaLean.Design.PressureEnergyRigidity
