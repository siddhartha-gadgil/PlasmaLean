/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeSlice

/-! # Identification of a limiting phase density with the measured cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Physical

variable (r : Physical d L hi α K)

/-- Identify the representative in the product phase space via
separation of the six L¹ cell traces at a prescribed time. -/
theorem identify {t : ℝ} (ht : t ∈ Icc 0 10) {f : Species.Phase → ℝ}
    (l : r.Frame t f) : ∀ᵐ x, ⇑(r.cells t x) =ᵐ[Species.μ] fun y => f (x, y) := by
  have ih := memLp_one_iff_integrable.mp (Every.env_lp b.P b.box (Λ * b.R + 10) L 1)
  have i := l.int ih
  let F := i.toL1 f
  have eq : ∀ᵐ x, ⇑(atPoint F x) =ᵐ[Species.μ] fun y => f (x, y) := by
    filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top F,
      Measure.ae_ae_of_ae_prod i.coeFn_toL1] with x a b
    exact a.trans b
  suffices e : r.cells t =ᵐ[volume] atPoint F by
    filter_upwards [e, eq] with x v w
    rwa [v]
  apply separate
  intro d
  have m : Integrable (fun x => d.read (atPoint F x)) := by
    obtain ⟨C, _, h⟩ := d.bounded
    have j := i.mul_bdd (d.meas.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun y => h y.2)
    apply j.integral_prod_left.congr
    filter_upwards [eq] with x c
    apply integral_congr_ae
    filter_upwards [c] with y v
    exact congrArg (· * d.weight y) v.symm
  apply ae_eq_of_integral_contDiff_smul_eq (read_int r.traces d t).locallyIntegrable
    m.locallyIntegrable
  intro a ca ka
  obtain ⟨φ, j, k, h⟩ := d.test ca ka
  have a := r.traces.trace t ht φ j k
  have b := (Every.pairing (t:=t) i (atPoint F) eq j).trans (l.test φ j k)
  simpa only [h _ ht, smul_eq_mul] using a.trans b.symm
end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
