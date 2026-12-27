/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBirthAverage

/-! # Daughter identities on the calibrated pressure launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

def neutralMean (d t T a n : ℝ) (p : Space × Space) :=
  17589+capped T p.1+capped T p.2-alphaMean d t T a n p

namespace BirthMass
variable {d t T a n : ℝ} {p : Space × Space} {k c : ℝ → ℝ} (h : BirthMass d t a n)
include h

theorem neutral_power (pt : 0 < T) (off : ∀ y ≥ 200, c y = 0) (p : Space × Space) :
    neutralMean d t T a n p * accepted c k d t T p =
      ((∫ ω : Direction, neutronEnergy d t T a n p ω ∂solidAngle)/solidAngle.real univ) *
        accepted c k d t T p := by
  by_cases z : accepted c k d t T p = 0
  · simp only [z,mul_zero]
  obtain ⟨hp,cp⟩ := incident_support pt off z
  have i : Integrable (fun ω : Direction => alphaEnergy d t T a n p ω) solidAngle := by
    have co : Continuous (fun ω : Direction => alphaEnergy d t T a n p ω) := by
      unfold alphaEnergy alphaV kick
      fun_prop
    exact co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (ω : Direction) : neutronEnergy d t T a n p ω =
      17589+incident T p-alphaEnergy d t T a n p ω :=
    eq_sub_of_add_eq' (h.conservation pt hp (show ‖(ω : Space)‖ = 1 by simp))
  simp_rw [e]
  rw [integral_sub (integrable_const _) i,integral_const,smul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ solid_pos.ne',h.average_alpha pt hp,neutralMean,sub_mul,
    h.alpha_weighted pt off,cp]
  ring

/-- The calibrated law uses actual angular averages for both daughter powers.
The balances and fast transfer band hold for every accepted direction. -/
theorem launch (k : ℝ → ℝ) :
    ∃ T : ℝ, ∃ ht : T ∈ Icc 15 15.01,
      PlasmaLean.Circular.Construction.Flow.Persist.Burn.Launch
        (window_filter.cut ht).law (capped T) ∧
      Measurable (alphaMean d t T a n) ∧
      (∀ p, alphaMean d t T a n p ∈ Icc 3500 3900) ∧
      ∀ p, accepted window k d t T p ≠ 0 →
        13689 ≤ neutralMean d t T a n p ∧
        ∀ ω : Direction,
          a • alphaV d t T a n p ω + n • neutronV d t T a n p ω = impulse d t T p ∧
          alphaEnergy d t T a n p ω + neutronEnergy d t T a n p ω =
            17589+capped T p.1+capped T p.2 ∧
          alphaEnergy d t T a n p ω ∈ Ioo 1500 6500 := by
  obtain ⟨T,ht,l⟩ := window_launch
  refine ⟨T,ht,l,alphaMean_measurable ..,alphaMean_range d t T a n,?_⟩
  intro p z
  have pt : 0 < T := by linarith [ht.1]
  obtain ⟨hp,cp⟩ := incident_support pt window_off z
  constructor
  · unfold neutralMean
    linarith [hp.1,(alphaMean_range d t T a n p).2]
  intro ω
  have u : ‖(ω : Space)‖ = 1 := by simp
  exact ⟨h.momentum ..,(h.conservation pt hp u).trans (by rw [cp,add_assoc]),h.transfer pt hp u⟩

end BirthMass

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
