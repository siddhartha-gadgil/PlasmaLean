/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakAperture

/-! # The same global and local balances for every adequate aperture -/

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

variable (tr : Every.Traces b P m q rate T L R M g x₀ U H J u)
    (supp : Supported T A u) (wide : A ≤ D)
include tr supp wide

theorem dynamics (old : GlobalDynamics (Sensors.radial _ d F hi) b P m q rate T L R g x₀ U H J)
    (fl : L ≤ F) :
    GlobalDynamics (Sensors.radial _ d D hd) b P m q rate T L R g x₀ U H J := by
  have eq {t : ℝ} (ht : t ∈ Icc 0 T) (φ : Weight) :=
    (test (d := d) (hd := hd) tr supp wide ht φ).trans (old.dynamics.raw_test fl ht φ).symm
  refine ⟨⟨old.dynamics.measurable,old.dynamics.density,?_,?_,?_⟩,old.support,old.timeInt,
    old.current,old.continuous,?_,?_⟩
  · exact old.dynamics.stopped.mono fun _ k => ⟨k.box,k.fuel,k.support⟩
  · intro t ht c r pr
    obtain ⟨V,K,data,bal⟩ := old.dynamics.balance t ht c r pr
    refine ⟨V,K,data,fun φ a b => ?_⟩
    rw [terminal,eq (Ioo_subset_Icc_self ht)]
    exact bal φ a b
  · filter_upwards [old.dynamics.trace,ae_restrict_mem measurableSet_Ioc] with t h ht c r pr
    obtain ⟨V,K,data,bal⟩ := h c r pr
    refine ⟨V,K,data,fun φ a => ?_⟩
    rw [terminal,eq (Ioc_subset_Icc_self ht)]
    exact bal φ a
  · intro t ht φ a b e
    rw [terminalField,eq (Ioo_subset_Icc_self ht)]
    exact old.balance t ht φ a b e
  filter_upwards [old.trace,ae_restrict_mem measurableSet_Ioc] with t h ht φ a b
  rw [terminalField,eq (Ioc_subset_Icc_self ht)]
  exact h φ a b

theorem trace (t : ℝ) (ht : t ∈ Icc 0 T) (φ : Weight) (a : Test φ)
    (c : ∀ i, ContDiff ℝ 2 (φ i)) :
    (∫ x, integralTest (cellTest φ (WithLp.toLp 2 (t,x))) (u t x)) =
      terminalField (Sensors.radial _ d D hd) b P m q rate t L g x₀
        (fun r => ⇑(forced U (fun s => -J s) r)) H φ := by
  rw [terminalField,test tr supp wide ht]
  exact tr.trace t ht φ a c

theorem balance (raw : RawEnergy b P T L g x₀ U J) (pt : 0 ≤ T) :
    GlobalEnergy (Sensors.radial _ d D hd) b P T L g x₀ U J := by
  have eq := cooling (d := d) (hd := hd) tr supp wide
  have int := raw.cooling.congr_ae (g := totalCooling (Sensors.radial _ d D hd) b P L g)
    (by rw [uIoc_of_le pt]; exact eq.symm)
  obtain ⟨E,_,e,_,y⟩ := raw.balance
  refine ⟨fun t ht => int.mono_set ?_,?_⟩
  · rw [uIcc_of_le ht.1,uIcc_of_le pt]
    exact Icc_subset_Icc_right ht.2.le
  filter_upwards [e,ae_restrict_mem measurableSet_Ioc] with t h ht
  have i := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) eq
  rw [← h,intervalIntegral.integral_of_le ht.1.le,integral_congr_ae i,
    ← intervalIntegral.integral_of_le ht.1.le]
  exact y t (Ioc_subset_Icc_self ht)

end Aperture
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
