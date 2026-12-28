/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationEnergy
public import PlasmaLean.Design.CircularMovingGraphRelLedgerNeutron

/-! # Uniform bounds and continuity of activated physical rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

/-- The activated quantity has an extension to a bounded continuous measurement
on a momentum fiber. Its value on admissible data uses the intrinsic law. -/
structure Meter (P : Parameters) (M L B : ℝ) (f : Cell → ℝ) : Prop where
  nonneg : 0 ≤ B
  vacuum : f 0 = 0
  bound : ∀ u, Packed P M L u → f u ∈ Icc 0 B
  extension : ∃ F : Cell → ℝ, Continuous F ∧ ∀ u, Packed P M L u → F u = f u

variable {M L B : ℝ} {P : Parameters} (b : Calibrated)

theorem vacuum : rawGate b 0 = 0 := by
  have j : rawCount (0 : Cell) 2 = 0 := by
    apply integral_eq_zero_of_ae
    exact species_ae (Lp.coeFn_zero ℝ 1 Species.μ) _
  unfold rawGate
  simp only [j,Real.smoothTransition.zero_of_nonpos
    (show ((0:ℝ)-0.6)*(0.15)⁻¹ ≤ 0 by norm_num),mul_zero,zero_mul]

private theorem metered (p : 0 ≤ M) {f : Cell → ℝ} {F : Sensors → Cell → ℝ}
    (c : ∀ s, Continuous (F s)) (j : ∀ s u, F s u ∈ Icc 0 B)
    (a : ∀ s u, Covered P s L u → (s.theta b).value 0 u ≠ 0 → F s u = f u) :
    Meter P M L B (fun u => rawGate b u * f u) := by
  let v := witness p L
  have e (u : Cell) (d : Packed P M L u) :
      (v.theta b).value 0 u * F v u = rawGate b u * f u := by
    have z : Covered P v L u := cover d
    rw [← z.gate b 0]
    by_cases i : (v.theta b).value 0 u = 0
    · simp [i]
    rw [a v u z i]
  refine ⟨(j v 0).1.trans (j v 0).2,by rw [vacuum,zero_mul],?_,
    ⟨_,((v.theta b).lip 0).continuous.mul (c v),e⟩⟩
  intro u d
  rw [← e u d]
  have k := (v.theta b).bound 0 u
  exact ⟨mul_nonneg k.1 (j v u).1,(mul_le_of_le_one_left (j v u).1 k.2).trans (j v u).2⟩

theorem score_meter (p : 0 ≤ M) {W : Space × Space → ℝ} (a : Observable P W B) :
    Meter P M L (B * P.rate) (fun u => rawGate b u * rawScore P W u) := by
  apply metered b p (F := fun _ => score P W)
  · exact fun _ => (a.lip (p:=1) (Or.inl rfl)).continuous
  · exact fun _ => a.cap
  · exact fun _ _ z _ => score_raw P W z.fuel

theorem events_meter (p : 0 ≤ M) : Meter P M L P.rate (events b P) := by
  have h := score_meter b p (L:=L) (observable_one P)
  rw [one_mul] at h
  exact h

theorem produced_meter (p : 0 ≤ M) : Meter P M L (3900*P.rate) (produced b P) :=
  score_meter b p (observables P).2.1

theorem fuel_scaled {θ c : ℝ} (p : 0 < θ) {y : Space × Space} (n : Kernel.kernel c θ y ≠ 0) :
    fuelK (Kernel.momenta θ y) = Kernel.incidentK θ y := by
  have d : energyAt θ y.1 ≤ 200 := by
    by_contra! j
    exact n (by rw [Kernel.kernel,window_off _ j.le,zero_mul,zero_mul])
  have e : energyAt θ y.2 ≤ 200 := by
    by_contra! j
    exact n (by rw [Kernel.kernel,window_off _ j.le,mul_zero,zero_mul])
  have h (m : ℝ) (q : 0 < m) (x : Space) : shellK m (m • x) = Collision.K m x := by
    change Kernel.kineticTest m (m • x) = _
    rw [Kernel.kineticTest,Collision.H_scaled q,Collision.K,mul_sub,mul_one]
  rw [Kernel.incidentK,Kernel.fuelK_eq (by norm_num [Bosch.D]) Collision.masses.1 p d,
    Kernel.fuelK_eq (by norm_num [Bosch.Tm]) Collision.masses.2.1 p e]
  simp only [fuelK,Kernel.momenta,h _ Collision.positive.1,h _ Collision.positive.2.1]
  rfl

theorem fuel_observable (P : Parameters) : Observable P fuelK 400 := by
  have c := (shellK_smooth Collision.positive.1).continuous.comp
    (continuous_fst (Y:=Space))
  have d := (shellK_smooth Collision.positive.2.1).continuous.comp
    (continuous_snd (X:=Space))
  refine ⟨(c.add d).measurable,by norm_num,?_⟩
  intro z n
  have t : (0:ℝ) < 15 := by norm_num
  obtain ⟨y,rfl⟩ := Kernel.Local.momenta_onto t z
  rw [Kernel.Local.accepted_momenta P.c t] at n
  refine ⟨add_nonneg (shellK_nonneg _ _) (shellK_nonneg _ _),?_⟩
  rw [fuel_scaled t n]
  exact (le_abs_self _).trans (Kernel.incidentK_bound 15 y)

theorem loss_meter (p : 0 ≤ M) : Meter P M L (400*P.rate) (lossK b P) :=
  score_meter b p (fuel_observable P)

theorem transfers_meter (p : 0 ≤ M) : Meter P M L 15 (transfers b) := by
  apply metered b p (F:=fun s => s.w.J)
  · exact fun s => (s.w.J_reg.lip.choose_spec 0).continuous
  · exact fun s => s.w.J_bound
  intro s u d n
  rw [(s.w.transfer_eq (s.live b n)).1,s.raw_fast d.box d.band]

theorem deposit_meter (p : 0 ≤ M) : Meter P M L 105000 (deposit b) := by
  apply metered b p (F:=fun s => s.w.Ptr)
  · exact fun s => ((s.w.Ptr_reg s.band).lip.choose_spec 0).continuous
  · exact fun s u => (s.w.transfer_bounds s.band u).2.2
  intro s u d n
  rw [(s.w.transfer_eq (s.live b n)).2.1,← s.raw_deposit d.box d.band,
    ← s.raw_fast d.box d.band,Sensors.deposited,sub_add_cancel]

theorem removed_meter (p : 0 ≤ M) : Meter P M L (Sensors.limit P) (removed b P) := by
  apply metered b p (F:=fun s => (s.coldPower b P).val 0)
  · exact fun s => ((s.coldPower b P).lip 0).continuous
  · exact fun s u => (s.coldPower b P).bound 0 u
  intro s u d n
  rw [s.removed_eq b P d.box n,s.raw_removed b P d.box d.fuel d.band d.full]

theorem radiation_meter (p : 0 ≤ M) : Meter P M L 200 (radiation b) := by
  apply metered b p (F:=fun s => s.v.lossRad b)
  · exact fun s => ((s.v.lossRad_reg b).lip.choose_spec 0).continuous
  · exact fun s => s.v.lossRad_range b
  intro s u d n
  obtain ⟨c,e,k⟩ := s.v.gate_physical b d.box n
  rw [s.v.lossRad_eq b 0,s.v.radiation_eq b 0 u c.le,
    s.v.mean_eq b d.box e.le (Ioo_subset_Icc_self k),s.raw_mean d.box d.full]
  simp only [Window.ions,s.raw_number d.box d.full,rawRadiation]

theorem extracted_meter (p : 0 ≤ M) :
    Meter P M L (Sensors.limit P) (extracted b P) := by
  have j := removed_meter (P:=P) (L:=L) b p
  have k := radiation_meter (P:=P) (L:=L) b p
  obtain ⟨F,c,h⟩ := j.extension
  obtain ⟨G,d,l⟩ := k.extension
  refine ⟨j.nonneg,by rw [extracted,j.vacuum,k.vacuum,sub_zero],?_,
    ⟨_,c.sub d,fun u a => by rw [Pi.sub_apply,h u a,l u a,extracted]⟩⟩
  intro u a
  refine ⟨?_,(sub_le_self _ (k.bound u a).1).trans (j.bound u a).2⟩
  rw [extracted,removed,rawLoss,radiation,rawRemoved,← mul_sub,add_sub_cancel_left]
  exact mul_nonneg (((cover a).gate b 0) ▸ ((witness p L).theta b).bound 0 u |>.1)
    (cooling_nonneg _ _)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
