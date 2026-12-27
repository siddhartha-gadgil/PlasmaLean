/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnPanelLaunch
public import PlasmaLean.Design.CircularMovingGraphBurnCalibrateSmooth

/-! # Conditional daughter energies on the accepted launch product -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

/-- Each coefficient is the corresponding mass divided by twice the joule value of a keV. -/
structure BirthMass (d t a n : ℝ) : Prop where
  hd : 0 < d
  ht : 0 < t
  ha : 0 < a
  hn : 0 < n
  defect : d+t ≤ 1.005*(a+n)
  fraction : n/(a+n) ∈ Icc 0.2 0.202

def incident (T : ℝ) (p : Space × Space) := energyAt T p.1 + energyAt T p.2

/-- Momentum in the same scaled units as the mass coefficients. -/
def impulse (d t T : ℝ) (p : Space × Space) :=
  d • (physicalPair d t T p).1 + t • (physicalPair d t T p).2

def recoil (d t T a n : ℝ) (p : Space × Space) := ‖impulse d t T p‖^2/(a+n)

def rawAlpha (d t T a n : ℝ) (p : Space × Space) :=
  n/(a+n)*(17589 + incident T p) + (1-2*(n/(a+n)))*recoil d t T a n p

/-- A continuous extension meeting the global bounds used for the power comparison. -/
def alphaMean (d t T a n : ℝ) (p : Space × Space) :=
  min 3900 (max 3500 (rawAlpha d t T a n p))

theorem alphaMean_range (d t T a n : ℝ) (p : Space × Space) :
    alphaMean d t T a n p ∈ Icc 3500 3900 :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

theorem alphaMean_measurable (d t T a n : ℝ) : Measurable (alphaMean d t T a n) := by
  have m := (physicalPair d t T).continuous_of_finiteDimensional
  unfold alphaMean rawAlpha incident energyAt recoil impulse
  exact (show Continuous _ by fun_prop).measurable

variable {d t T a n : ℝ} {p : Space × Space} {k c : ℝ → ℝ}

theorem incident_support (pt : 0 < T) (off : ∀ y ≥ 200, c y = 0)
    (hp : accepted c k d t T p ≠ 0) :
    incident T p ∈ Icc 0 400 ∧ incident T p = capped T p.1 + capped T p.2 := by
  unfold accepted at hp
  have l : energyAt T p.1 ≤ 200 := le_of_not_ge fun h =>
    hp (by rw [off _ h,zero_mul,zero_mul])
  have r : energyAt T p.2 ≤ 200 := le_of_not_ge fun h =>
    hp (by rw [off _ h,mul_zero,zero_mul])
  rw [incident,capped,capped,min_eq_left l,min_eq_left r]
  exact ⟨⟨by unfold energyAt; positivity,by linarith⟩,rfl⟩

private theorem scale (hd : 0 < d) (hT : 0 < T) (v : Space) :
    d * ‖(√(d/T))⁻¹ • v‖^2 = energyAt T v := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
  unfold energyAt
  field_simp

namespace BirthMass
variable (h : BirthMass d t a n)
include h

theorem incident_eq (pt : 0 < T) (p : Space × Space) :
    incident T p = relative d t (physicalPair d t T p) + center d t (physicalPair d t T p) := by
  rw [kinetic_sum h.hd h.ht,incident,← scale h.hd pt,← scale h.ht pt]
  rfl

theorem recoil_bounds (pt : 0 < T) (p : Space × Space) :
    0 ≤ recoil d t T a n p ∧ recoil d t T a n p ≤ 1.005 * incident T p := by
  have hd := h.hd
  have ht := h.ht
  have ha := h.ha
  have hn := h.hn
  have eq : recoil d t T a n p = (d+t)/(a+n)*center d t (physicalPair d t T p) := by
    unfold recoil impulse center
    field_simp
  rw [eq,h.incident_eq pt]
  have b : 0 ≤ center d t (physicalPair d t T p) := by unfold center; positivity
  have g : 0 ≤ relative d t (physicalPair d t T p) := by unfold relative; positivity
  have f := (div_le_iff₀ (by positivity : 0 < a+n)).mpr h.defect
  exact ⟨by positivity,by nlinarith⟩

theorem raw_bounds (pt : 0 < T) (hp : incident T p ∈ Icc 0 400) :
    rawAlpha d t T a n p ∈ Icc 3500 3900 := by
  obtain ⟨b,r⟩ := h.recoil_bounds pt p
  obtain ⟨l,u⟩ := h.fraction
  have z : recoil d t T a n p ≤ 402 := by linarith [hp.2]
  unfold rawAlpha
  constructor
  · nlinarith [hp.1]
  · nlinarith [hp.1,hp.2,mul_le_mul u hp.2 hp.1 (by norm_num)]

theorem alpha_weighted (pt : 0 < T) (off : ∀ y ≥ 200, c y = 0) (p : Space × Space) :
    alphaMean d t T a n p * accepted c k d t T p =
      rawAlpha d t T a n p * accepted c k d t T p := by
  by_cases e : accepted c k d t T p = 0
  · simp only [e,mul_zero]
  have b := h.raw_bounds pt (incident_support pt off e).1
  rw [alphaMean,max_eq_right b.1,min_eq_right b.2]

end BirthMass

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
