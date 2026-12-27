/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschChannel
public import PlasmaLean.Design.CircularMovingGraphBurnBirthLaunch
public import PlasmaLean.Design.CircularMovingGraphBurnEvolution
public import PlasmaLean.Design.CircularMovingGraphBurnPerformance

/-! # The homogeneous ten-second burn from the accepted cross section -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set


open MeasureTheory Fields
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/-- Input masses d and t have units m/(2J₀). Convert the reduced mass
to 10⁻³⁰ kg for the microscopic law. -/
noncomputable def reduced (d t : ℝ) := 320435326800000 * (d*t/(d+t))

lemma physical_speed {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (p : Space × Space) :
    speed (reduced d t) (relative d t p) = ‖p.1-p.2‖ := by
  have s : 320435326800000 * relative d t p / reduced d t = ‖p.1-p.2‖^2 := by
    unfold relative reduced
    field_simp
  rw [speed,s, Real.sqrt_sq (norm_nonneg _)]

/-- The launch, law, reservoirs, energy identities at each accepted pair,
and finite-duration performance all refer to the same trajectory. Numerical
moment bounds and existence of a solution are conclusions of this theorem. -/
theorem pulse {d t a n c q S : ℝ} {h : ℝ → ℝ}
    (mass : BirthMass d t a n) (hm : reduced d t ∈ Icc 2001 2005)
    (gate : Gate h) (hc : c ∈ Icc 52000 52002)
    (scale : q ∈ Icc 0.009 0.01) (duration : S ∈ Icc 9.75 10) :
    ∃ T, ∃ ht : T ∈ Icc (15:ℝ) 15.01,
      let μ := (window_filter.cut ht).law
      let k := accepted window (rate h c (reduced d t)) d t T
      ∃ u v x, Cell μ μ q S k u v (capped T) (capped T) (alphaMean d t T a n) x ∧
      (∀ p, k p ≠ 0 →
        13689 ≤ neutralMean d t T a n p ∧
        ∀ ω : Direction,
          a • alphaV d t T a n p ω + n • neutronV d t T a n p ω = impulse d t T p ∧
          alphaEnergy d t T a n p ω + neutronEnergy d t T a n p ω =
            17589+capped T p.1+capped T p.2 ∧
          alphaEnergy d t T a n p ω ∈ Ioo 1500 6500) ∧
    Pulse x S ∧
    (∀ s ∈ Icc 0 S,
      0.8645 < (∫ z, u s z ∂μ) ∧ 0.8645 < (∫ z, v s z ∂μ) ∧
      11.4 < 2/3 * ((∫ z, capped T z * u s z ∂μ) / (∫ z, u s z ∂μ)) ∧
      11.4 < 2/3 * ((∫ z, capped T z * v s z ∂μ) / (∫ z, v s z ∂μ)) ∧
      10.4 < 2*(x s).u/3 ∧
      (2:ℝ)/3 * (fuelEnergy μ (capped T) u s + fuelEnergy μ (capped T) v s + (x s).WF +
        22.5*(x s).ash + (x s).WE) = 30 ∧
      3 < (x s).C ∧ (x s).C < 27) ∧
    0.04091 < (x S).b ∧
    13.08 < fusion x S / input x S ∧ 2.33 < netDeposit x S / input x S := by
  obtain ⟨T,ht,l,meas,range,law⟩ := mass.launch (rate h c (reduced d t))
  obtain ⟨m,b,r,z,e⟩ := moments mass.hd mass.ht ht gate hc hm
  obtain ⟨u,v,x,cell⟩ := exists_cell scale ⟨by linarith [duration.1],duration.2⟩
    m b r z l l e meas range
  exact ⟨T,ht,u,v,x,cell,law,cell.performance duration.1⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
