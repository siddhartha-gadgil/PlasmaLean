/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCommonFamily

/-! # A fixed aperture for the physical reaction and cooling channels -/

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

/-- Every-time support can be much smaller than the radius used
to extract the solution. -/
def Supported (T A : ℝ) (u : ℝ → Space → Cell) :=
  ∀ t ∈ Icc 0 T, ∀ᵐ x, ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) A → u t x y = 0

/-- The complete local readout at a cell. -/
structure Exact (s : Sensors) (b : Calibrated) (P : Parameters) (c : Cell) : Prop where
  count : ∀ i, s.v.number i c = rawCount c i
  mean : s.v.meanEnergy c = rawMean c
  gate : s.v.physicalGate b c = rawGate b c
  fast : s.w.number 4 c = rawFast c
  deposit : s.deposited c = rawDeposit c
  removed : s.removed b P c = rawRemoved b P c
  loss : localLoss s b P c = rawLoss b P c
  law : ∀ᵐ y ∂Species.μ, s.law b P c y = rawLaw b P c y

theorem read {c : Cell} (box : Box M c) (fuel : Ceiling fuels P.A c)
    (supp : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) A → c y = 0) (wide : A ≤ D) :
    Exact (Sensors.radial _ d D hd) b P c := by
  let s := Sensors.radial _ d D hd
  have h : ∀ᵐ y ∂Species.μ, s.v.χ y.2 * c y = c y := by
    filter_upwards [supp] with y off
    by_cases a : y.2 ∈ closedBall (0:Space) A
    · rw [mem_closedBall,dist_zero_right] at a
      rw [show s.v.χ y.2 = 1 from Rel.Transfer.Window.outer_plateau M d D _ (a.trans wide),one_mul]
    rw [off a,mul_zero]
  exact ⟨s.raw_number box h,s.raw_mean box h,s.raw_gate b box h,s.raw_fast box rfl,
    s.raw_deposit box rfl,s.raw_removed b P box fuel rfl h,s.raw_loss b P box fuel rfl h,
    s.raw_eq b P box fuel rfl h⟩

variable (tr : Every.Traces b P m q rate T L R M g x₀ U H J u)
    (supp : Supported T A u) (wide : A ≤ D)
include tr supp wide

theorem read_all (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∀ᵐ x, Exact (Sensors.radial _ d D hd) b P (u t x) :=
  (supp t ht).mono fun x j => read (tr.box t x) (tr.fuel t x) j wide

theorem law :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x,
      Exact (Sensors.radial _ d D hd) b P (Transport.stateAt L g t x) := by
  filter_upwards [tr.slices,ae_restrict_mem measurableSet_Ioc] with t e a
  filter_upwards [e,read_all (d := d) (hd := hd) tr supp wide t
    (Ioc_subset_Icc_self a)] with x eq h
  exact eq ▸ h

theorem test {t : ℝ} (a : t ∈ Icc 0 T) (φ : Weight) :
    (∫ r in (0:ℝ)..t, lawMoment (Sensors.radial _ d D hd) b P L g φ r) =
      ∫ r in (0:ℝ)..t, unrestricted b P L g φ r := by
  rw [intervalIntegral.integral_of_le a.1,intervalIntegral.integral_of_le a.1]
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right a.2) le_rfl)
    (law (d := d) (hd := hd) tr supp wide)] with r v
  apply integral_congr_ae
  filter_upwards [v] with x w
  apply integral_congr_ae
  filter_upwards [w.law] with y i
  exact congrArg (· * _) i

theorem cooling :
    totalCooling (Sensors.radial _ d D hd) b P L g =ᵐ[volume.restrict (Ioc 0 T)]
      rawCooling b P L g := by
  filter_upwards [law (d := d) (hd := hd) tr supp wide] with t v
  exact integral_congr_ae (v.mono fun _ h => h.loss)

end Aperture
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
