/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteQuiet

/-! # A positive-volume equilibrium core in the physical kinetic pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {τ b c a Λ : ℝ} {d : Device τ b}
open LaunchSI

theorem dilute_inside (d : Device τ b) (a Λ : ℝ) :
    d.diluteCore a Λ ⊆ DiluteMaxwell.vessel a Λ d.W :=
  fun _ h => d.wall.gap (subset_closure (d.v.dom.nested h.1))

theorem DiluteClear.volume_pos (h : d.DiluteClear a Λ) (pl : 0 < Λ) :
    0 < volume (d.diluteCore a Λ) :=
  (d.dilute_open a pl).measure_pos volume ⟨_,h.1 (mem_range_self (0:AnglePoint))⟩

variable {tol : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s rate d.W C Λ tol}

theorem quiet_balance (ha : 0 < a) (pl : 0 < Λ) (u : r.Undisturbed)
    {t : ℝ} (ht : t ∈ Icc 0 (a^2*10)) :
    let D := d.diluteCore a Λ
    EqOn (DiluteMaxwell.electric a r t) 0 D ∧
    EqOn (DiluteMaxwell.magnetic a r t) (d.launchField a Λ) D ∧
    VacuumField D (DiluteMaxwell.magnetic a r t) ∧
    Equilibrium D (permeability Gyro.epsVac) (fun _ => 512696.52288/a^2)
      (DiluteMaxwell.magnetic a r t) ∧
    ∀ᵐ z ∂volume.restrict D, ∀ X Y, physicalStress r t X Y z = 512696.52288/a^2 * ⟪X,Y⟫ := by
  classical
  intro D
  have op := d.dilute_open a pl
  obtain ⟨f,g⟩ := quiet_fields ha u ht
  have v : VacuumField D (DiluteMaxwell.magnetic a r t) :=
    vacuum_restrict (d := a^2) (k := (a^2)⁻¹) (u.vacuum d.vac pl (dilute_time ha ht))
      op (fun _ h => h) (fun _ _ => rfl)
  refine ⟨f,g,v,constant_equilibrium v _ _,?_⟩
  have m := Measure.quasiMeasurePreserving_smul (volume : Measure Space)
    (inv_ne_zero (pow_pos ha 2).ne')
  filter_upwards [ae_restrict_mem op.measurableSet,ae_restrict_of_ae
    (m.ae (r.stress_off_collar (dilute_time ha ht)))] with z hz l X Y
  have e : (a^2)⁻¹ • z ∉ collar d.v (SI.light*Λ) (SI.light*13) :=
    fun bad => hz.2 (cthickening_mono
      (mul_le_mul_of_nonneg_left (by norm_num : (13:ℝ) ≤ 23) light_pos.le) _ bad)
  have i : Dilation.back (SI.light*Λ) ((a^2)⁻¹ • z) ∈ core d.v.R d.v.z := hz.1
  rw [physical_stress_eq,l e X Y,equilibriumStress,TraceVacuum.pressure,
    piecewise_eq_of_mem _ _ _ i]
  ring

/-- One physical winding, two current-free surfaces and a fixed open core
throughout the measured pulse. All pointwise magnetic conclusions in the
interior are independent of the choice of continuous representative. -/
structure DiluteProtected (d : Device τ b) (a : ℝ)
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s rate d.W C Λ tol) : Prop where
  scale : 0 < a
  positive : 0 < Λ
  launch : d.DiluteLaunch a Λ (DiluteMaxwell.magnetic a r 0) (size_pos scale positive)
  electric : DiluteMaxwell.electric a r 0 = 0
  stress : ∀ᵐ z, ∀ X Y, physicalStress r 0 X Y z = d.launchPressure a Λ z * ⟪X,Y⟫
  maxwell : DiluteMaxwell.Equations a r
  clear : d.DiluteClear a Λ
  inside : d.diluteCore a Λ ⊆ DiluteMaxwell.vessel a Λ d.W
  region : IsOpen (d.diluteCore a Λ) ∧ 0 < volume (d.diluteCore a Λ)
  transform : ∀ t ∈ Icc 0 (a^2*10), ∀ φ ψ : ℝ,
    let D := size a Λ
    EmbeddedCurrentFreeTransform (permeability Gyro.epsVac) (DiluteMaxwell.magnetic a r t)
      {⟨D • d.pair.R,D • d.pair.z,d.u₁.ι,φ⟩,⟨D • d.pair.S,D • d.pair.w,d.u₂.ι,ψ⟩} 0 (1/3)
  balanced : ∀ t ∈ Icc 0 (a^2*10),
    let D := d.diluteCore a Λ
    EqOn (DiluteMaxwell.electric a r t) 0 D ∧
    EqOn (DiluteMaxwell.magnetic a r t) (d.launchField a Λ) D ∧
    VacuumField D (DiluteMaxwell.magnetic a r t) ∧
    Equilibrium D (permeability Gyro.epsVac) (fun _ => 512696.52288/a^2)
      (DiluteMaxwell.magnetic a r t) ∧
    ∀ᵐ z ∂volume.restrict D, ∀ X Y, physicalStress r t X Y z = 512696.52288/a^2 * ⟪X,Y⟫
  unique : ∀ t ∈ Icc 0 (a^2*10), ∀ F : Space → Space,
    let D := d.diluteCore a Λ
    ContinuousOn F D → F =ᵐ[volume.restrict D] DiluteMaxwell.magnetic a r t →
      EqOn F (DiluteMaxwell.magnetic a r t) D

theorem protected_of_clear (ha : 0 < a) (pl : 0 < Λ)
    (u : r.Undisturbed) (q : d.pair.Clear (SI.light*Λ)) : d.DiluteProtected a r := by
  have z := dilute_clear ha q
  refine ⟨ha,pl,realized_launch ha pl u.1,(canonical_release ha u.1).1,release_pressure r ha,
    DiluteMaxwell.laws ha d.wall r,z,d.dilute_inside a Λ,⟨d.dilute_open a pl,z.volume_pos pl⟩,
    fun _ ht => quiet_transform ha pl u z ht,fun _ ht => quiet_balance ha pl u ht,?_⟩
  intro t ht F D c m
  have h := (quiet_balance ha pl u ht).2.2.1
  exact Measure.eqOn_of_ae_eq m c h.contDiffOn.continuousOn
    (by rw [h.isOpen.interior_eq]; exact subset_closure)

theorem dilute_protection {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3)
      d.W C Λ tol} (ha : 0 < a) (p : d.Protected r) : d.DiluteProtected a r :=
  protected_of_clear ha p.positive p.undisturbed p.clear

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
