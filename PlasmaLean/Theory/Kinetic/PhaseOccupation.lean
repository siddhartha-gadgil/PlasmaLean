/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.WallMomentum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A phase-occupation obstruction to a cold, pressure-bearing material edge

Assume a nonnegative semiclassical electron distribution per unit physical volume
and Cartesian velocity volume. An upper bound on occupation and an upper bound
on its centered second moment together bound its number density. Combining this
with quasineutrality and the passive-wall moment bound excludes low incident
power at a material boundary carrying the nominal scalar plasma pressure.
-/

public section
namespace PlasmaLean.Kinetic.PhaseOccupation

open MeasureTheory Set

/-- Cartesian squared speed relative to a freely chosen center (in particular the
electron mean velocity). The integration measure is ordinary SI velocity volume. -/
@[expose] def speedSq (u v : Fin 3 → ℝ) : ℝ := ∑ i, (v i - u i) ^ 2

/-- Split velocity space at the cube of half-width R. Inside, the bound is the
occupation times the exact volume. Outside, one coordinate already costs R².
The estimate applies to arbitrary, possibly anisotropic phase densities. -/
theorem density_moment (f : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) {R cap : ℝ}
    (hR : 0 < R) (hf : Integrable f) (hK : Integrable fun v => speedSq u v * f v)
    (hb : ∀ᵐ v, f v ∈ Icc (0 : ℝ) cap) :
    R ^ 2 * (∫ v, f v) ≤ R ^ 2 * cap * (2 * R) ^ 3 + ∫ v, speedSq u v * f v := by
  let lo := fun i => u i - R
  let hi := fun i => u i + R
  let box := Icc lo hi
  have hbox : MeasurableSet box := measurableSet_Icc
  have ordered : lo ≤ hi := fun i => by dsimp [lo, hi]; linarith
  have volbox : volume.real box = (2 * R) ^ 3 := by
    rw [Measure.real, Real.volume_Icc_pi_toReal ordered]
    simp [lo, hi, show ∀ i, u i + R - (u i - R) = 2 * R by intro i; ring]
  have ib : Integrable (box.indicator (fun _ => R ^ 2 * cap)) volume :=
    (integrableOn_const (s := box) isCompact_Icc.measure_lt_top.ne).integrable_indicator hbox
  have hm := integral_mono_ae (hf.const_mul (R ^ 2)) (ib.add hK) (hb.mono fun v hv => by
    dsimp only [Pi.add_apply]
    by_cases inside : v ∈ box
    · rw [indicator_of_mem inside]
      exact (mul_le_mul_of_nonneg_left hv.2 (sq_nonneg R)).trans
        (le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hv.1))
    · rw [indicator_of_notMem inside, zero_add]
      have coord : ∃ i, R ≤ |v i - u i| := by
        by_contra! small
        exact inside ⟨fun i => by have := (abs_lt.mp (small i)).1; dsimp [lo]; linarith,
          fun i => by have := (abs_lt.mp (small i)).2; dsimp [hi]; linarith⟩
      obtain ⟨i, hi'⟩ := coord
      have sq := pow_le_pow_left₀ hR.le hi' 2
      rw [sq_abs] at sq
      apply mul_le_mul_of_nonneg_right _ hv.1
      exact sq.trans (Finset.single_le_sum (fun j _ => sq_nonneg (v j - u j)) (Finset.mem_univ i)))
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add ib hK, integral_indicator hbox, setIntegral_const,
    smul_eq_mul, volbox] at hm
  linarith only [hm]

/-- The two-spin semiclassical SI cap is 2m³/h³, since p = mv. -/
theorem electron_occupation_cap {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 9.11e-31) :
    2 * m ^ 3 / (6.62607015e-34 : ℝ) ^ 3 ≤ 5.21e9 := by
  apply (div_le_iff₀ (by norm_num)).2
  linarith only [pow_le_pow_left₀ hm hm' 3]

/-- Quasineutral D–T has at most one heaviest fuel ion and one electron of mass
per electron. At a wall bearing at least 320 kPa, the electron occupation
and centered energy bound control total mass even when no density cap is set. -/
theorem mass_of_nominal_pressure {n moment p ρ : ℝ} (hp : 320000 ≤ p)
    (box : 120000 ^ 2 * n ≤ (120000 : ℝ) ^ 2 * 5.21e9 * (2 * 120000) ^ 3 + moment)
    (energy : 9.10e-31 * moment ≤ 3 * p) (neutral : ρ ≤ 5.02e-27 * n) :
    409600 * ρ ≤ p := by
  linarith only [box, energy, neutral, hp]

/-- With any passive return law and a nonrelativistic normal kinetic stress
covering the full wall pressure, 320 kPa entails at least 51.2 MW/m² of incident
power. The counted mass and both one-way energies refer to the same wall trace. -/
theorem passive_nominal_incidence {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (vn : X → ℝ) {ρ p incident returned : ℝ}
    (hvn : ∀ᵐ x ∂ν, 0 ≤ vn x) (h₂ : Integrable (fun x => vn x ^ 2) ν)
    (h₃ : Integrable (fun x => vn x ^ 3) ν) (hρ : 0 < ρ) (hp : 320000 ≤ p)
    (occ : 409600 * ρ ≤ p) (mass : ν.real univ ≤ ρ) (stress : p ≤ ∫ x, vn x ^ 2 ∂ν)
    (energy : (∫ x, vn x ^ 3 ∂ν) ≤ 2 * (incident + returned)) (passive : returned ≤ incident) :
    51.2e6 ≤ incident := by
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hs : (640 : ℝ) ≤ Real.sqrt (p / ρ) :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ hρ).2 (by linarith only [occ]))
  have bound := WallMomentum.passive_incident hvn h₂ h₃ hρ hp₀ mass stress energy passive
  linarith only [bound, mul_le_mul_of_nonneg_left hs hp₀, hp]

/-- For a 10 MW/m² incident limit, a passive wall can carry less than 34% of
the nominal reference pressure as normal particle stress whenever the electron
occupation and energy yield the same mass limit. The remaining stress has to
be relieved before the material or transmitted by another channel. -/
theorem stress_fraction_at_ten_megawatts {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (vn : X → ℝ) {ρ p incident returned : ℝ}
    (hvn : ∀ᵐ x ∂ν, 0 ≤ vn x) (h₂ : Integrable (fun x => vn x ^ 2) ν)
    (h₃ : Integrable (fun x => vn x ^ 3) ν) (hρ : 0 < ρ) (hp : 320000 ≤ p)
    (occ : 409600 * ρ ≤ p) (mass : ν.real univ ≤ ρ)
    (energy : (∫ x, vn x ^ 3 ∂ν) ≤ 2 * (incident + returned)) (passive : returned ≤ incident)
    (cap : incident ≤ 10e6) : (∫ x, vn x ^ 2 ∂ν) < 0.34 * p := by
  by_contra! stress
  have hs₀ : 0 ≤ 0.34 * p := by linarith only [hp]
  have hs : (373 : ℝ) ≤ Real.sqrt ((0.34 * p) / ρ) :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ hρ).2 (by linarith only [occ, hρ]))
  have bound := WallMomentum.passive_incident hvn h₂ h₃ hρ hs₀ mass stress energy passive
  linarith only [bound, mul_le_mul_of_nonneg_left hs hs₀, hp, cap]

/-- At the N-232 edge even the cold tag alone has at least 99 times nominal
electron density. Its allocated pressure fraction cannot tend to zero in a
semiclassical model with bounded positive occupation. -/
theorem cold_fraction_floor {n moment δ : ℝ} (hn : 99e20 ≤ n)
    (box : 4000 ^ 2 * n ≤ (4000 : ℝ) ^ 2 * 5.21e9 * (2 * 4000) ^ 3 + moment)
    (energy : 9.10e-31 * moment ≤ 3 * (δ * 160217.6634)) : 2.1e-7 < δ := by
  linarith only [hn, box, energy]

/-- Compose actual velocity integrals with a passive material trace. The electron
centered pressure is at most the total scalar pressure and the trace carries
that pressure as normal kinetic stress. Quasineutral fuel bounds its mass.
This conclusion needs no chosen edge density or Maxwellian velocity law. -/
theorem wall_floor_of_occupation {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (vn : X → ℝ) (f : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ)
    {m ρ p incident returned : ℝ} (hm : m ∈ Icc (9.10e-31 : ℝ) 9.11e-31)
    (hf : Integrable f) (hK : Integrable fun v => speedSq u v * f v)
    (hb : ∀ᵐ v, f v ∈ Icc (0 : ℝ) (2 * m ^ 3 / (6.62607015e-34 : ℝ) ^ 3))
    (thermal : m * (∫ v, speedSq u v * f v) ≤ 3 * p)
    (neutral : ρ ≤ 5.02e-27 * ∫ v, f v)
    (hvn : ∀ᵐ x ∂ν, 0 ≤ vn x) (h₂ : Integrable (fun x => vn x ^ 2) ν)
    (h₃ : Integrable (fun x => vn x ^ 3) ν) (hρ : 0 < ρ) (hp : 320000 ≤ p)
    (mass : ν.real univ ≤ ρ) (stress : p ≤ ∫ x, vn x ^ 2 ∂ν)
    (flux : (∫ x, vn x ^ 3 ∂ν) ≤ 2 * (incident + returned)) (passive : returned ≤ incident) :
    51.2e6 ≤ incident := by
  have hc := electron_occupation_cap (le_trans (by norm_num) hm.1) hm.2
  have hb' : ∀ᵐ v, f v ∈ Icc (0 : ℝ) 5.21e9 :=
    hb.mono fun _ hv => ⟨hv.1, hv.2.trans hc⟩
  have box := density_moment f u (by norm_num : (0 : ℝ) < 120000) hf hK hb'
  have nonneg : 0 ≤ ∫ v, speedSq u v * f v := integral_nonneg_of_ae (hb.mono fun v hv =>
    mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (v i - u i)) hv.1)
  have energy := (mul_le_mul_of_nonneg_right hm.1 nonneg).trans thermal
  exact passive_nominal_incidence ν vn hvn h₂ h₃ hρ hp
    (mass_of_nominal_pressure hp box energy neutral) mass stress flux passive

end PlasmaLean.Kinetic.PhaseOccupation
