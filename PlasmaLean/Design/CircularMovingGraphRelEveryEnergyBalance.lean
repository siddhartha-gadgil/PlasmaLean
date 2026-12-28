/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryEnergyFinite
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCoilEnergy

/-! # The two energy balances on a single family of simultaneous time slices -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open GraphMetric.Cuts Sample
namespace Every

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {L R M e t : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell}

variable (p : Traces b P masses (charges e) rate 10 L R M g x₀ U H J u)


open GraphMetric RelBackground

/-- Both Maxwell energy balances use the same actual cells, with no freedom to
change the particle energy at exceptional times. The loss is integrated from
these cells, and each spatial integral is finite even at the endpoints. -/
structure EnergyBalance (b : Calibrated) (P : Parameters) (u : ℝ → Space → Cell) (x₀ : Total)
    (U : MaxwellGroup.State) (H : Space → Space) (J : ℝ → MaxwellGroup.State) : Prop where
  finite : ∀ t, (∀ x, Integrable (fun y => u t x y * Collision.H (masses y.1) y.2) Species.μ) ∧
      Integrable (fun x => ∫ y, u t x y * Collision.H (masses y.1) y.2 ∂Species.μ)
  particle_continuous : ContinuousOn (particle u) (Icc 0 10)
  initial : particle u 0 = moment (energy masses) 0 x₀
  loss_finite : ∀ t, Integrable (fun x => rawLoss b P (u t x)) ∧ 0 ≤ removed b P u t
  loss_integrable : IntervalIntegrable (removed b P u) volume 0 10
  balance : ∀ t ∈ Icc 0 10, ‖forced U (fun r => -J r) t‖^2/2 + particle u t +
      (∫ s in (0:ℝ)..t, removed b P u s) = ‖U‖^2/2 + particle u 0
  total : ∃ h : MemLp H 2 volume, ∀ t ∈ Icc 0 10,
      ‖forced U (fun r => -J r) t + coilState h‖^2/2 + particle u t +
        (∫ s in (0:ℝ)..t, removed b P u s) = ‖U + coilState h‖^2/2 + particle u 0

include p in
/-- Identifying both representatives separately with the same continuous
moment makes both balances valid for the actual cells at every time. -/
theorem energy_balance (w : WholePulse b P masses (charges e) rate 10 L R M g x₀ U H J)
    (pm : 0 ≤ M) (mh : Measurable H) (ih : IntegrableOn H (ball 0 (R+1)))
    (hr : ∀ i, Measurable (rate i)) (sg : Singular L rate)
    (raw : RawEnergy b P 10 L g x₀ U J) (coil : CoilEnergy b P 10 L g x₀ U H J) :
    EnergyBalance b P u x₀ U H J := by
  obtain ⟨E,c,j,i,d⟩ := raw.balance
  obtain ⟨h,E',c',j',_,d'⟩ := coil
  have a := particle_eq p w pm mh ih hr sg c j
  have a' := particle_eq p w pm mh ih hr sg c' j'
  have at0 : particle u 0 = moment (energy masses) 0 x₀ :=
    (a (left_mem_Icc.mpr (by norm_num))).symm.trans i
  refine ⟨particle_finite p,particle_cont p w pm mh ih hr sg,at0,removed_finite p pm,?_,?_,h,?_⟩
  · apply raw.cooling.congr_ae
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact (removed_eq p).symm
  · intro t ht
    rw [← a ht,removed_prefix p ht,at0]
    exact d t ht
  · intro t ht
    rw [← a' ht,removed_prefix p ht,at0]
    exact d' t ht


end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
