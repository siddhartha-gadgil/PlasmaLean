/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBulkPulse

/-! # A time-regularity criterion for the centered thermal pulse rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields MeasureTheory Liouville Contract
open scoped ENNReal Interval

variable {φ : ℝ → Phase → Phase} {k h T β δ H ρ : ℝ}
    {G : Vec3 → Vec3} {U S D : Set Space}

/-- Surviving Maxwellian fraction at a physical time, selecting the new step at a join. -/
def fractionAt (φ : ℝ → Phase → Phase) (U : Set Space) (h T : ℝ) (x v : Space) :=
  1 - deficit φ U h ⌊T/h⌋₊ (T - (⌊T/h⌋₊:ℝ)*h) (Liouville.phase x v)

/-- Spatial integral of the specified local kinetic moment in energy units. -/
def energyAt (φ : ℝ → Phase → Phase) (U D : Set Space) (h β ρ : ℝ)
    (m : ℝ → (Space → ℝ) → ℝ) (T : ℝ) :=
  ρ / (velocityLaw β true).real univ * ∫ x in D, m β (fractionAt φ U h T x)

theorem bulk_zero (f : ReversibleFlow k G φ) (md : MeasurableSet D)
    (du : D ⊆ U) : energyAt φ U D h β ρ bulk 0 = 0 := by
  have init (x) (hx : x ∈ D) : fractionAt φ U h 0 x = fun _ => 1 := by
    funext v
    have safe : Liouville.phase x v ∈ clearLeg φ U 0 := by
      intro s hs
      rw [le_antisymm hs.2 hs.1,neg_zero,f.start]
      simpa [loc] using du hx
    simp [fractionAt,deficit,missed,safe,turns]
  have zero : (∫ x in D, bulk β (fractionAt φ U h 0 x)) = ∫ _x in D, (0:ℝ) := by
    apply setIntegral_congr_fun md
    intro x hx
    simp only [init x hx]
    simp [bulk,momentum,maxwellian_mean β]
  simp [energyAt,zero]

/-- Absolute continuity of the actual integrated bulk correction suffices to turn
the kinetic rate into an integrable rate for the centered thermal budget. -/
theorem FlightBudget.thermal_rate (b : FlightBudget φ U D true h β δ H ρ)
    (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G) (op : IsOpen U)
    (ph : 0 < h) (pb : 0 < β) (pr : 0 ≤ ρ) (pd : 0 < δ) (hd : δ < 1)
    (sub : D ⊆ S) (du : D ⊆ U) (md : MeasurableSet D) (fd : volume D ≠ ⊤)
    (hist : ThermalHistory φ U S h β δ H)
    (ac : AbsolutelyContinuousOnInterval (energyAt φ U D h β ρ bulk) 0 H) :
    ∃ q : PulseRate H,
      (∀ t, q.rate t = b.outward.rate t + deriv (energyAt φ U D h β ρ bulk) t) ∧
      ∀ t ∈ Icc 0 H,
        energyAt φ U D h β ρ centered t = b.live 0 - q.total t ∧
        q.total t ∈ Icc 0 (δ/(1-δ) * b.live 0) := by
  let J := energyAt φ U D h β ρ bulk
  refine ⟨⟨fun t => b.outward.rate t + deriv J t,
    b.outward.integrable.add ac.intervalIntegrable_deriv⟩, fun _ => rfl, ?_⟩
  intro T ht
  have subI : uIcc 0 T ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  have pre : AbsolutelyContinuousOnInterval J 0 T := ac.mono subI
  have j0 : J 0 = 0 := bulk_zero f md du
  have int := intervalIntegral.integral_add (b.outward.intervalIntegrable_prefix ht)
    pre.intervalIntegrable_deriv
  rw [pre.integral_deriv_eq_sub,j0,sub_zero] at int
  obtain ⟨n,t,r,eq,bal,_,lo,hi⟩ := b.thermal_balance f cg op pb pr pd hd sub md fd
    (hist.observed T ht) ht
  have fl : ⌊T/h⌋₊ = n := by
    rw [← eq]
    apply (Nat.floor_eq_iff (div_nonneg (add_nonneg (by positivity) r.1) ph.le)).mpr
    exact ⟨(le_div_iff₀ ph).mpr (by linarith [r.1]), (div_lt_iff₀ ph).mpr (by linarith [r.2])⟩
  have frac : fractionAt φ U h T = fun x v => 1-deficit φ U h n t (Liouville.phase x v) := by
    unfold fractionAt
    rw [fl,← eq,add_sub_cancel_left]
  change energyAt φ U D h β ρ centered T =
      b.live 0 - (∫ t in (0:ℝ)..T, b.outward.rate t + deriv J t) ∧
    (∫ t in (0:ℝ)..T, b.outward.rate t + deriv J t) ∈ _
  rw [int]
  change energyAt φ U D h β ρ centered T = b.live 0 - (b.outward.total T + J T) ∧
    b.outward.total T + J T ∈ _
  unfold J energyAt
  rw [frac]
  refine ⟨by linarith only [bal], by linarith only [bal,hi], by linarith only [bal,lo]⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
