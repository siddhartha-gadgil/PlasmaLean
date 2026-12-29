/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteLaunchBalance

/-! # Coil currents on the physical conductor volumes -/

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

def physicalAmps (d : Device τ b) (a Λ : ℝ) : Fin d.n → ℝ :=
  fun i => LaunchSI.factor a Λ * d.amps i

def physicalCurrent (d : Device τ b) (p : 0 < size a Λ) :=
  totalCurrent (fun i => (d.mount i).dilate p) (size a Λ*d.ρ) (d.physicalAmps a Λ)

def physicalTubes (d : Device τ b) (p : 0 < size a Λ) :=
  ⋃ i, ((d.mount i).dilate p).tube (size a Λ*d.ρ)

/-- Finite-radius coil currents, field and plasma equilibrium, with all
distances, currents, pressures and permeability in the physical units. -/
structure DiluteWinding (d : Device τ b) (p : 0 < size a Λ) : Prop where
  turns : ∀ i, (∫ z in closedBall (0 : DiskPoint) (size a Λ*d.ρ),
    ((d.mount i).dilate p).density (size a Λ*d.ρ) (d.physicalAmps a Λ i) z) =
      d.physicalAmps a Λ i
  amps : d.physicalAmps a Λ ≠ 0
  current : d.physicalCurrent p ≠ 0
  support : 0 < volume (Function.support (d.physicalCurrent p))
  bounded : BoundedWinding (permeability Gyro.epsVac) (d.physicalCurrent p)
  separated : Pairwise (fun i j => Disjoint (((d.mount i).dilate p).tube (size a Λ*d.ρ))
    (((d.mount j).dilate p).tube (size a Λ*d.ρ)))
  compact : IsCompact (d.physicalTubes p)
  clear : DiluteMaxwell.vessel a Λ d.W ⊆ (d.physicalTubes p)ᶜ
  off : ∀ z ∉ d.physicalTubes p, d.physicalCurrent p z = 0
  vacuum : VacuumField (d.physicalTubes p)ᶜ
    (volumeField (permeability Gyro.epsVac) (d.physicalCurrent p))
  field : volumeField (permeability Gyro.epsVac) (d.physicalCurrent p) = d.incidentField a Λ
  balance : Equilibrium (d.physicalTubes p)ᶜ (permeability Gyro.epsVac)
    (d.launchPressure a Λ) (d.launchField a Λ)

theorem density_formula (d : Device τ b) (p : 0 < size a Λ) (z : Space) :
    d.physicalCurrent p z = (magneticUnit (Gyro.epsVac/a^2))⁻¹ •
      (size a Λ)⁻¹ • totalCurrent d.mount d.ρ d.amps (Dilation.back (size a Λ) z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,e,_⟩ := d.family _ p
  have g : d.physicalAmps a Λ =
      (magneticUnit (Gyro.epsVac/a^2))⁻¹ • (size a Λ • d.amps) := by
    ext i
    simp only [physicalAmps,LaunchSI.factor,Pi.smul_apply,smul_eq_mul]
    ring
  unfold physicalCurrent
  rw [g,Amplitude.winding,Pi.smul_apply]
  exact congrArg ((magneticUnit (Gyro.epsVac/a^2))⁻¹ • ·) (congrFun e z)

theorem dilute_winding (d : Device τ b) (ha : 0 < a) (pl : 0 < Λ) :
    d.DiluteWinding (size_pos ha pl) := by
  let p := size_pos ha pl
  obtain ⟨ok,cl,sep,_,_,_,_,_,_,_,_,_,_,_,_,balance⟩ := d.family _ p
  obtain ⟨cp,sub,off,vac,_⟩ := finite_vacuum (μ := permeability Gyro.epsVac)
    ok cl (d.physicalAmps a Λ)
  have w := Amplitude.family d.family (effective_pos ha) (mul_pos (pow_pos ha 2) pl)
  simp only [mul_left_comm SI.light (a^2) Λ] at w
  obtain ⟨cuts,amps,cur,pos,_,_,_,field,_⟩ := w
  refine ⟨cuts,amps,cur,pos,bounded_winding _ cl _ _,sep,cp,?_,off,vac,?_,?_⟩
  · rw [vessel_eq]
    intro z hz
    exact sub ⟨Dilation.back (size a Λ) z,interior_subset
      (d.wall.wall.inside (subset_closure hz)),smul_inv_smul₀ p.ne' z⟩
  · rw [← d.winding] at field
    change volumeField (permeability (Gyro.epsVac/a^2)) (d.physicalCurrent p) =
      magneticUnit (Gyro.epsVac/a^2) • (d.H ∘ Dilation.back (size a Λ)) at field
    have eq : volumeField (permeability Gyro.epsVac) (d.physicalCurrent p) =
        (a^2)⁻¹ • volumeField (permeability (Gyro.epsVac/a^2)) (d.physicalCurrent p) := by
      funext z
      rw [permeability_eq,Pi.smul_apply,volumeField,volumeField,smul_smul,← mul_div_assoc,
        inv_mul_cancel_left₀ (pow_pos ha 2).ne']
    rw [eq,field,smul_smul,strength_eq ha]
    rfl
  have e := Amplitude.equilibrium (magnetic_positive Gyro.eps_pos)
    pulsePermeability_pos balance
  rw [magnetic_match Gyro.eps_pos] at e
  have f := LaunchSI.equilibrium e a⁻¹
  rw [smul_smul,inv_pow,← div_eq_inv_mul] at f
  exact f

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
