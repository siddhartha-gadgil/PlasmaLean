/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteInstruments
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteJoint
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwell

/-! # The thermal and electromagnetic fields with a single paid observation -/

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

/-- All four thermal distributions see exactly the fields in Maxwell's
equations. The full instrument readout and the paid performance refer
to one history on the extended clock. -/
def Coupled (a ρ Bmax : ℝ) (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)
    (h : PulseHistory 10) : Prop :=
  Equations (a^2) r.system ∧
  DiluteMaxwell.Equations a r ∧
  field (a^2) r.system.E = DiluteMaxwell.electric a r ∧
  field (a^2) r.system.B = DiluteMaxwell.magnetic a r ∧
  Ceiling a ρ Λ Bmax r.system ∧
  ∃ m q, d.DiluteRun a r ρ m q p h ∧
  ∃ ha : 0 < a^2, ∃ cost : ℝ, ∃ hc : 0 ≤ cost,
    let w := history (a^2) (addDebit h cost hc)
    let fee := d.diluteDebit a ρ Λ q (p.U 1)
    0 < fee ∧
    (w.startupAbsorbed : ℝ) = ((history (a^2) h).startupAbsorbed : ℝ) + fee ∧
    Instruments (a^2) (SI.light*Λ) Gyro.epsVac r.system r.input.state.signals r.input.state.charge
      p.grid p.U w ∧ FinitePulsePerformance (target ha (spatialTarget p.labels.cuts.geometry)) w

theorem coupled {Bmax : ℝ} (rec : d.Record p o draw E₀ B₀ Z F r)
    (ha : 1 ≤ a) (u : Joint a ρ Bmax p r (o.history r)) :
    Coupled a ρ Bmax p r (o.history r) := by
  obtain ⟨e,c,m,q,b,pk,cost,hc,positive,launch,goal⟩ := u
  have l := mul_pos light_pos rec.protected_core.positive
  have i := instruments (ε:=Gyro.epsVac) (s:=r.system) (ρ:=r.input.state.charge)
    pk (one_le_pow₀ ha) l p.labels.cuts rec.readings.passed
  refine ⟨e,DiluteMaxwell.laws b.positive d.wall r,rfl,rfl,c,m,q,b,
    pk,cost,hc,positive,launch,?_,goal⟩
  exact ⟨i.profiles,i.particles,i.heat,i.thermal,i.electric⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
