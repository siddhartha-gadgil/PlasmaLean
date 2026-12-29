/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorRun

/-! # Recovering local equations by cancellation of the global transport term -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

open Sample


open FieldData


namespace Aperture

variable {T L R M A F D : ℝ} {d : 0 ≤ M} {hi : Collision.A+7000 ≤ F}
    {hd : Collision.A+7000 ≤ D} {b : Calibrated} {P : Parameters}
    {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {H : Space → Space}
    {x₀ : Total} {U : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell}

/-- A global measurement with the same initial and field terms has
the same local kinetic terms. Restriction to a ball need not introduce
a new observer compatibility requirement. -/
theorem recover {s : Sensors} (tr : Every.Traces b P m q rate T L R M g x₀ U H J u)
    (old : GlobalDynamics s b P m q rate T L R g x₀ U H J)
    (raw : WholePulse b P m q rate T L R M g x₀ U H J) (fl : L ≤ F) :
    GlobalDynamics (Sensors.radial _ d F hi) b P m q rate T L R g x₀ U H J := by
  have supp : Supported T L u := fun t _ => ae_of_all _ (tr.support t)
  let s' := Sensors.radial _ d F hi
  have actual {t : ℝ} (ht : t ∈ Icc 0 T) (φ : Weight) :
      terminalField s' b P m q rate t L g x₀
        (fun w => ⇑(forced U (fun r => -J r) w)) H φ =
      kineticRHS b P m q rate t L g x₀ U H J φ := by
    unfold s' terminalField
    rw [test tr supp fl ht]
    rfl
  have same {t : ℝ} (ht : t ∈ Icc 0 T) (φ : Weight) (c : Space) (r : ℝ)
      (V : MaxwellGroup.State) (K : ℝ → MaxwellGroup.State)
      (eq : terminalField s b P m q rate t L g x₀
          (fun w => ⇑(forced U (fun l => -J l) w)) H φ =
        kineticRHS b P m q rate t L g x₀ U H J φ) :
      terminal s b P m q rate t L g x₀ c r V K H φ =
        terminal s' b P m q rate t L g x₀ c r V K H φ := by
    have h := eq.trans (actual ht φ).symm
    rw [terminalField,terminalField] at h
    exact congrArg (· + streamLimit m q t L g φ c r V K H) (add_right_cancel h)
  refine ⟨⟨raw.measurable,raw.density,?_,?_,?_⟩,raw.support,raw.timeInt,
    raw.current,raw.continuous,?_,?_⟩
  · exact raw.bounds.mono fun _ a => ⟨a.1,a.2.1,a.2.2⟩
  · intro t ht c r pr
    obtain ⟨V,K,data,bal⟩ := old.dynamics.balance t ht c r pr
    refine ⟨V,K,data,fun φ a j => ?_⟩
    exact (bal φ a j).trans (same (Ioo_subset_Icc_self ht) φ c r V K
      ((old.balance t ht φ a.1 a.2.1 j).symm.trans (raw.balance t ht φ a.1 a.2.1 j)))
  · filter_upwards [old.dynamics.trace,old.trace,raw.trace,ae_restrict_mem measurableSet_Ioc]
      with t h g₀ g₁ ht c r pr
    obtain ⟨V,K,data,bal⟩ := h c r pr
    exact ⟨V,K,data,fun φ a => (bal φ a).trans (same (Ioc_subset_Icc_self ht) φ c r V K
      ((g₀ φ a.1 a.2.1).symm.trans (g₁ φ a.1 a.2.1)))⟩
  · intro t ht φ a c j
    exact (raw.balance t ht φ a c j).trans (actual (Ioo_subset_Icc_self ht) φ).symm
  filter_upwards [raw.trace,ae_restrict_mem measurableSet_Ioc] with t h ht φ a c
  exact (h φ a c).trans (actual (Ioc_subset_Icc_self ht) φ).symm

end Aperture

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
