/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteLayer

/-! # The field outside a single fixed neighborhood during the whole pulse -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Bath.Burn.Rel.Einstein Grey

variable {tol : ℝ}

variable {τ b c a : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
      (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}
open Brightness PhotonCost Device


theorem outside (ha : 0 < a) (u : r.Undisturbed)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (a^2*10)) {z : Space}
    (hz : z ∉ layer d a (SI.light*Λ)) :
    DiluteMaxwell.electric a r t z = 0 ∧
      DiluteMaxwell.magnetic a r t z = d.launchField a Λ z := by
  have e : (a^2)⁻¹ • z ∉ MeteredRun.collar d.v (SI.light*Λ) (SI.light*23) := hz
  have h := u.2 _ (clock_time (sq_pos_of_pos ha) ht) _ e
  have j := u.2 0 (by norm_num) _ e
  rw [← (canonical_release ha u.1).2]
  simp only [DiluteMaxwell.electric,DiluteMaxwell.magnetic,DiluteMaxwell.rescale,zero_div,
    h.1,h.2,j.2,smul_zero,and_self]

/-- The ceiling holds on the entire launch, then simultaneously at
all times off one fixed compact set of small relative volume. -/
structure Exterior (a Bmax δ : ℝ) (d : Device τ b)
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol) :
    Prop where
  protected_pulse : d.DiluteProtected a r
  launch : ∀ z, ‖DiluteMaxwell.magnetic a r 0 z‖ < Bmax ∧ ‖d.incidentField a Λ z‖ < Bmax ∧
    ‖DiluteMaxwell.magnetic a r 0 z - d.incidentField a Λ z‖ < Bmax
  compact : IsCompact (layer d a (SI.light*Λ))
  volume_bound : volume.real (layer d a (SI.light*Λ)) <
    δ * volume.real (DiluteMaxwell.vessel a Λ d.W)
  quiet : ∀ t ∈ Icc (0:ℝ) (a^2*10), ∀ z ∉ layer d a (SI.light*Λ),
    DiluteMaxwell.electric a r t z = 0 ∧
    DiluteMaxwell.magnetic a r t z = d.launchField a Λ z ∧
    ‖DiluteMaxwell.magnetic a r t z‖ < Bmax

theorem exterior {Bmax δ : ℝ} (ha : 0 < a) (u : d.Protected r)
    (v : ∀ z, ‖d.launchField a Λ z‖ < Bmax ∧ ‖d.incidentField a Λ z‖ < Bmax ∧
      ‖d.launchField a Λ z - d.incidentField a Λ z‖ < Bmax)
    (b : volume.real (layer d a (SI.light*Λ)) <
      δ * volume.real (DiluteMaxwell.vessel a Λ d.W)) : Exterior a Bmax δ d r := by
  have i := dilute_protection ha u
  refine ⟨i,?_,?_,b,?_⟩
  · rw [i.launch.field]
    exact v
  · rw [layer,region_eq (sq_pos_of_pos ha)]
    exact (collar_compact d.v (mul_pos light_pos u.positive) _).image (by fun_prop)
  intro t ht z hz
  obtain ⟨w,y⟩ := outside ha u.undisturbed ht hz
  exact ⟨w,y,y.symm ▸ (v z).1⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
