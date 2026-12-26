/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.IsotropicWall
import all PlasmaLean.Theory.Kinetic.IsotropicWall

/-!
# Quasineutral bulk profiles for stationary isotropic energy spectra

Each species uses one nonnegative measure on total energy throughout the bulk. Lowering
its potential energy strictly raises its density if the higher threshold already has a
positive population. Thus two points obeying the singly ionized D–T neutrality equation
with plasma present must have the same electrostatic potential and the same species moments.
This assumes neither a Maxwellian nor any restriction on the ambient static magnetic field.
A non-neutral Debye sheath, additional orbit invariants, different populations on disconnected
orbits, and an absorbing boundary with a depleted velocity distribution require other closures.
-/

public section
noncomputable section

namespace PlasmaLean.IsotropicWall

open MeasureTheory

namespace Species

private theorem speed_mono_of_lower_energy (s : Species) {a b E : ℝ}
    (h : s.charge * b ≤ s.charge * a) : s.speed a E ≤ s.speed b E := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ s.mass_pos.le
  exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_left h E)) (by norm_num)

private theorem speed_lt_of_lower_energy (s : Species) {a b E : ℝ}
    (h : s.charge * b < s.charge * a) (ha : 0 < s.speed a E) : s.speed a E < s.speed b E := by
  have hE : 0 < E - s.charge * a := by
    by_contra! hn
    simp [speed, kinetic, max_eq_right hn] at ha
  have hE' : 0 ≤ E - s.charge * b := by linarith
  unfold speed kinetic
  rw [max_eq_left hE.le, max_eq_left hE']
  apply Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (by norm_num) hE.le) s.mass_pos.le)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left h E) (by norm_num))
    s.mass_pos

/-- Strict increase of density when the energy threshold falls and the high-threshold
population has positive density. The spectrum measure can include atoms and energy cutoffs. -/
theorem density_lt_of_lower_energy (s : Species) {a b : ℝ} (h : s.charge * b < s.charge * a)
    (ha : Integrable (s.speed a) s.spectrum) (hb : Integrable (s.speed b) s.spectrum)
    (hp : 0 < s.density a) : s.density a < s.density b := by
  refine lt_of_le_of_ne (s.density_of_lower_energy h.le ha hb) fun heq => ?_
  have hc : 0 < 4 * Real.pi / s.mass := div_pos (by positivity) s.mass_pos
  have hi : (∫ E, s.speed a E ∂s.spectrum) = ∫ E, s.speed b E ∂s.spectrum :=
    mul_left_cancel₀ hc.ne' heq
  have he := (integral_eq_iff_of_ae_le ha hb
    (ae_of_all _ fun _ => s.speed_mono_of_lower_energy h.le)).mp hi
  have hz : s.speed a =ᵐ[s.spectrum] (fun _ => (0 : ℝ)) := by
    filter_upwards [he] with E hE
    by_contra hn
    exact (s.speed_lt_of_lower_energy h (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn))).ne hE
  have hz' : s.density a = 0 := by simp [density, integral_congr_ae hz]
  exact hp.ne' hz'

end Species

/-- Finite number moments and local quasineutrality for singly charged D, T and electrons.
Positivity of the plasma density is a separate hypothesis of the uniqueness theorem. -/
structure NeutralDTAt (D T e : Species) (φ : ℝ) : Prop where
  /-- Finite deuteron density integral. -/
  deuteron : Integrable (D.speed φ) D.spectrum
  /-- Finite triton density integral. -/
  triton : Integrable (T.speed φ) T.spectrum
  /-- Finite electron density integral. -/
  electron : Integrable (e.speed φ) e.spectrum
  /-- Local quasineutrality in number densities. -/
  neutral : D.density φ + T.density φ = e.density φ

namespace NeutralDTAt

variable {D T e : Species} {a b : ℝ}

private theorem not_lt_of_populated (ha : NeutralDTAt D T e a) (hb : NeutralDTAt D T e b)
    (hD : 0 ≤ D.charge) (hT : 0 ≤ T.charge) (he : e.charge < 0)
    (hn : 0 < e.density a ∨ 0 < e.density b) : ¬ a < b := by
  intro hab
  have hion : e.density b ≤ e.density a := by
    rw [← hb.neutral, ← ha.neutral]
    exact add_le_add
      (D.density_of_lower_energy (mul_le_mul_of_nonneg_left hab.le hD) hb.deuteron ha.deuteron)
      (T.density_of_lower_energy (mul_le_mul_of_nonneg_left hab.le hT) hb.triton ha.triton)
  have hpos := hn.elim id (fun h => h.trans_le hion)
  exact (not_lt_of_ge hion) (e.density_lt_of_lower_energy (mul_lt_mul_of_neg_left hab he)
    ha.electron hb.electron hpos)

/-- Two quasineutral bulk points have identical potential if either has positive electron
density. The argument only needs the ion density changes to be non-strict. -/
theorem potential_eq (ha : NeutralDTAt D T e a) (hb : NeutralDTAt D T e b)
    (hD : 0 ≤ D.charge) (hT : 0 ≤ T.charge) (he : e.charge < 0) (hn : 0 < e.density a) :
    a = b := by
  exact le_antisymm (le_of_not_gt (hb.not_lt_of_populated ha hD hT he (Or.inr hn)))
    (le_of_not_gt (ha.not_lt_of_populated hb hD hT he (Or.inl hn)))

/-- Every species using its fixed energy spectrum has the same density and pressure at both
points. For physical pressure one supplies a finite third speed moment, as in `AtTemperature`. -/
theorem species_moments_eq (ha : NeutralDTAt D T e a) (hb : NeutralDTAt D T e b)
    (hD : 0 ≤ D.charge) (hT : 0 ≤ T.charge) (he : e.charge < 0) (hn : 0 < e.density a)
    (s : Species) : s.density a = s.density b ∧ s.pressure a = s.pressure b := by
  rw [ha.potential_eq hb hD hT he hn]
  exact ⟨rfl, rfl⟩

/-- A positive-density species has equal pressure temperatures at the two quasineutral points.
Thus a predeclared cooler quasineutral edge contradicts this closure for that species. -/
theorem species_temperature_eq (ha : NeutralDTAt D T e a) (hb : NeutralDTAt D T e b)
    (hD : 0 ≤ D.charge) (hT : 0 ≤ T.charge) (he : e.charge < 0) (hn : 0 < e.density a)
    {s : Species} {θa θb : ℝ} (hs : 0 < s.density a) (hta : s.AtTemperature a θa)
    (htb : s.AtTemperature b θb) : θa = θb := by
  obtain rfl := ha.potential_eq hb hD hT he hn
  exact mul_left_cancel₀ hs.ne' (hta.pressure_eq.symm.trans htb.pressure_eq)

/-- With three empty spectra neutrality holds at *every* potential, illustrating the role of
the positive population hypothesis. -/
theorem of_zero_spectra (hD : D.spectrum = 0) (hT : T.spectrum = 0) (he : e.spectrum = 0)
    (φ : ℝ) : NeutralDTAt D T e φ := by
  constructor <;> simp [hD, hT, he, Species.density]

end NeutralDTAt

end PlasmaLean.IsotropicWall
