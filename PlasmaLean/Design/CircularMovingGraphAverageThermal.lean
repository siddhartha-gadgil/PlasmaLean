/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJointTime
public import PlasmaLean.Design.CircularMovingGraphAverageRate

/-! # Centered energy on finite observation intervals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville


variable {G : Vec3 → Vec3} {k : ℝ} {φ : ℝ → Phase → Phase} {U : Set Space}


open scoped NNReal ENNReal






theorem FlightBudget.average_thermal {S D : Set Space} {h β δ H ρ : ℝ}
    (b : FlightBudget φ U D true h β δ H ρ)
    (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G) (op : IsOpen U)
    (ph : 0 < h) (pb : 0 < β) (pr : 0 ≤ ρ) (pd : 0 < δ) (hd : δ < 1)
    (sub : D ⊆ S) (md : MeasurableSet D) (fd : volume D ≠ ⊤)
    (hist : ThermalHistory φ U S h β δ H)
    {P w : ℝ} (pP : 0 ≤ P) (pw : 0 < w) (endpt : P+w ≤ H) :
    let E := energyAt φ U D h β ρ centered
    ∃ p : PulseRate P, (∀ t, p.rate t = (E t - E (t+w))/w) ∧
      ∀ T ∈ Icc 0 P, p.total T = windowMean E w 0 - windowMean E w T ∧
        |p.total T| ≤ δ/(1-δ)*b.live 0 ∧
        windowMean E w T ∈ Icc ((1-δ/(1-δ))*b.live 0) (b.live 0) := by
  intro E
  apply average_rate (energy_measurable f cg op D h ρ pb) pP pw
  intro T ht'
  have ht : T ∈ Icc 0 H := ⟨ht'.1,ht'.2.trans endpt⟩
  obtain ⟨n,t,r,eq,_,_,lo,hi⟩ := b.thermal_balance f cg op pb pr pd hd sub md fd
    (hist.observed T ht) ht
  have fl : ⌊T/h⌋₊ = n := by
    rw [← eq]
    apply (Nat.floor_eq_iff (div_nonneg (add_nonneg (by positivity) r.1) ph.le)).mpr
    exact ⟨(le_div_iff₀ ph).mpr (by linarith [r.1]), (div_lt_iff₀ ph).mpr (by linarith [r.2])⟩
  have frac : fractionAt φ U h T = fun x v => 1-deficit φ U h n t (Liouville.phase x v) := by
    unfold fractionAt
    rw [fl,← eq,add_sub_cancel_left]
  unfold energyAt
  rw [frac]
  exact ⟨lo,hi⟩

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
