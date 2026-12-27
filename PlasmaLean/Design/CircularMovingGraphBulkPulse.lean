/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBulkEnergy

/-! # Thermal energy floor from a signed kinetic pulse rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields MeasureTheory Liouville
open scoped ENNReal

/-- At every pulse prefix, the initial kinetic energy equals outward kinetic
transport plus local bulk motion plus thermal energy. The bound charges bulk motion
to the thermal budget without assuming a time derivative for that correction. -/
theorem FlightBudget.thermal_balance {φ : ℝ → Phase → Phase} {k h T β δ H ρ : ℝ}
    {G : Vec3 → Vec3} {U S D : Set Space}
    (b : FlightBudget φ U D true h β δ H ρ)
    (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G) (op : IsOpen U)
    (pb : 0 < β) (pr : 0 ≤ ρ) (pd : 0 < δ) (hd : δ < 1)
    (sub : D ⊆ S) (md : MeasurableSet D) (fd : volume D ≠ ⊤)
    (obs : Observed φ U S h β δ T) (ht : T ∈ Icc 0 H) :
    ∃ (n : ℕ) (t : ℝ), t ∈ Ico 0 h ∧ n*h+t = T ∧
      let a := fun x v => 1 - deficit φ U h n t (Liouville.phase x v)
      let c := ρ / (velocityLaw β true).real univ
      let W := c * ∫ x in D, centered β (a x)
      let J := c * ∫ x in D, bulk β (a x)
      W + J + b.outward.total T = b.live 0 ∧
      J ∈ Icc 0 (δ^2/(1-δ) * b.live 0) ∧
      W ∈ Icc ((1-δ/(1-δ))*b.live 0) (b.live 0) := by
  obtain ⟨n,t,ts,eq,fl⟩ := obs
  refine ⟨n,t,ts,eq,?_⟩
  intro a c W J
  have m := (deficit_measurable f.joint op h n t).comp phase_measurable
  have bound := fun x v => deficit_probability f U h n t (Liouville.phase x v)
  obtain ⟨e,l,u⟩ := fl.bulk_integral m bound pd hd sub md fd
  have pv := (velocity_total pb true).2
  have pc : 0 ≤ c := div_nonneg pr pv.le
  have raw : b.live T = c * ∫ x in D, rawEnergy β (a x) := by
    rw [← eq, b.actual n t ⟨ts.1,ts.2.le⟩, forward_local f cg op pb true md]
    rfl
  have bal : W + J + b.outward.total T = b.live 0 := by
    rw [b.balance T ht, raw]
    unfold W J a
    rw [e]
    ring
  have jl : 0 ≤ J := mul_nonneg pc l
  have ju : J ≤ δ^2/(1-δ) * b.live 0 := by
    refine (mul_le_mul_of_nonneg_left u pc).trans ?_
    rw [b.init]
    unfold c
    exact le_of_eq (by field_simp)
  obtain ⟨ol,ou⟩ := b.bounds T ht
  rw [← b.init] at ou
  have sum : δ^2/(1-δ) + δ = δ/(1-δ) := by
    have d := sub_pos.mpr hd
    field_simp
    ring
  refine ⟨bal, ⟨jl,ju⟩, ?_, by linarith only [bal,jl,ol]⟩
  rw [← sum]
  linarith only [bal,ju,ou]

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
