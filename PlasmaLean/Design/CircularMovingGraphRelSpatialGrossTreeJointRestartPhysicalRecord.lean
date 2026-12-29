/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalMassing
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysical
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCoupled

/-! # Physical fast-helium paths for every diluted operating record -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

end Gross.Tree

namespace Device
open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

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


open Kinetic Kinetic.Joint


set_option synthInstance.maxSize 256



open Restart.Dilated

/-- The physical observer sees one conversion law and one family of
continuous kinetic martingales. The population, launch phases, live
marginals and conversion events all scale together. -/
theorem Record.diluted_alphas (rec : d.Record p o draw E₀ B₀ Z F r)
    (ha : 0 < a) (pos : ∀ i, 0 ≤ α i) :
    DiluteMaxwell.Equations a r ∧ Dilute.Equations (a^2) r.system ∧
    ∃ u : FourTracks p.E r.system d.a.p P r.cells α,
    ∃ X U z H, Restart.Complete p.E u.aSystem 3 (conversion d.a.p r.cells)
      ((reactions p.E r.system d.a.p P r.cells).map (read Rel.Kernel.Local.alpha)) X U z H ∧
    let μ := Restart.Dilated.law (a^2) H
    let nominal := p.labels.cuts.geometry.count
      (occupied (Dilation.back (SI.light*Λ) ⁻¹' core d.v.S d.v.w) p.E)
    Martingales (pow_pos ha 2) 3 (DiluteMaxwell.electric a r) (DiluteMaxwell.magnetic a r)
      (fun s => (α 4 / s^3) / a^2) (conversion d.a.p r.cells) μ ∧
    μ.real univ = (a^2)^2 * (PulseEvents.count (o.history r) 1).total 10 ∧
    0 < (a^2)^2 * ((816.98/17589)*nominal) ∧
    (a^2)^2 * ((816.98/17589)*nominal) ≤ μ.real univ ∧
    μ.map (fun z => expand (a^2) (z first)) =
      scaleCount (a^2) ((reactions p.E r.system d.a.p P r.cells).map
        (read Rel.Kernel.Local.alpha)) ∧
    (μ.restrict {z | endTime (a^2) z < a^2*10}).map (fun z => expand (a^2) (z last)) =
      scaleCount (a^2) (slowed p.E u.aSystem d.a.p r.cells) ∧
    ∀ t ∈ Duration (a^2),
      (μ.restrict {z | t ∈ Icc (Restart.Dilated.launch (a^2) z) (endTime (a^2) z)}).map
        (fun z => phaseAt (a^2) z t) = scaleCount (a^2) (Kinetic.sample p.E u.aSystem 3 (t/a^2)) := by
  have k := pow_pos ha 2
  obtain ⟨u,_,_,m,b,l⟩ := rec.kinetic_tracks pos
  obtain ⟨X,U,z,H,q,_,h⟩ := rec.compensated_alpha (pos 4) u
  refine ⟨DiluteMaxwell.laws ha d.wall r,Dilute.equations k r.system,u,X,U,z,H,q,?_⟩
  dsimp only
  have j := Restart.Dilated.martingales q p.labels.cuts.reg_E k
  rw [u.fields.1,u.fields.2,u.spin] at j
  refine ⟨j,?_,mul_pos (pow_pos k _) b,?_,Restart.Dilated.starts q _,Restart.Dilated.conversions q k,
    fun _ e => Restart.Dilated.active q k e⟩
  · rw [Restart.Dilated.mass,h,m]
  rw [Restart.Dilated.mass,h]
  exact mul_le_mul_of_nonneg_left l (sq_nonneg _)
end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
