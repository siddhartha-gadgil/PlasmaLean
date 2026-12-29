/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDilutePaid
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCeiling

/-! # Simultaneous radiation, performance and charged transport on one record -/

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

/-- A single clock and spatial dilation serve the thermal equations,
the entire band and the cost of the initial photon population. -/
def Joint (a ρ Bmax : ℝ) (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)
    (h : PulseHistory 10) : Prop :=
  Equations (a^2) r.system ∧ Ceiling a ρ Λ Bmax r.system ∧
    ∃ m q, d.DiluteRun a r ρ m q p h ∧
      Paid a p.labels.cuts.geometry h (d.diluteDebit a ρ Λ q (p.U 1))

theorem joint {Bmax : ℝ} (rec : d.Record p o draw E₀ B₀ Z F r)
    (ha : 1 ≤ a) (family : d.DiluteScenarios a ρ Λ)
    (small : Real.sqrt (Conduction.peak d Gyro.epsVac ρ) / a < Bmax) :
    Joint a ρ Bmax p r (o.history r) := by
  obtain ⟨G,env,h⟩ := family
  have f := h rec
  exact ⟨equations (sq_pos_of_pos f.positive) _,ceiling rec f.positive env small,_,_,f,paid f ha⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
