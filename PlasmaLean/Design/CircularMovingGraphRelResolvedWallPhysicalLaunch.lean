/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalReadings
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthLocalization
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCellOrigin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedEnclosure

/-! # The physical launch set and vanishing cutoff integrals -/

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
open scoped Classical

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

/-- Closed initial gas in metres, including the whole smoothed edge. -/
def launchSet (v : Device τ β) (w Λ : ℝ) : Set Space :=
  Spatial.back ⁻¹' closure (gas v w Λ)

/-- Compactness of the actual launch set, without a propagation margin. -/
theorem launch_compact (v : Device τ β) (w : ℝ) (pl : 0 < Λ) :
    IsCompact (launchSet v w Λ) := by
  have k := (compact_enclosure v w pl).of_isClosed_subset isClosed_closure
    (closure_minimal (gas_subset (v:=v) (w:=w) (Λ:=Λ)) (compact_enclosure v w pl).isClosed)
  change IsCompact (Dilation.back SI.light ⁻¹' closure (gas v w Λ))
  rw [← Dilation.scaled_region light_pos]
  exact k.image (by fun_prop)

/-- Strict containment in the physical vessel comes from the launch,
independently of the path observation region. -/
theorem launch_inside (d : BalancedPulse b W S w Λ L F hi rate) :
    launchSet v w Λ ⊆ Dilation.back (SI.light*Λ) ⁻¹' v.W := by
  intro a h
  change Dilation.back (SI.light*Λ) a ∈ v.W
  rw [← CompleteRun.scale_back]
  exact d.initial.contained h

/-- The smooth seed is zero outside its gas region. -/
theorem origin_zero (d : BalancedPulse b W S w Λ L F hi rate) {a : Space}
    (h : a ∉ gas v w Λ) : d.origin a = 0 := by
  apply Lp.ext
  filter_upwards [d.origin_ae a,Lp.coeFn_zero ℝ 1 Species.μ] with y j e
  rw [j,e]
  exact by_contra fun m => h (d.initial.support _ m).1

/-- All charged positions sampled at launch, including the electron
sample used for the gate estimate, lie in the same compact set. -/
theorem launch_support (r : Measurement d) (D : Set Space) (i : Fin 4) :
    ∀ᵐ z ∂Gross.Tree.Kinetic.sample D r.system i 0, z.2.1 ∈ launchSet v w Λ := by
  have m : MeasurableSet {z : Gross.Tree.Kinetic.State | z.2.1 ∉ launchSet v w Λ} :=
    (launch_compact v w d.length).measurableSet.compl.preimage measurable_snd.fst
  have n : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  rw [ae_iff,← lintegral_indicator_one m,Crossing.snapshot _ _ _ _ (measurable_one.indicator m)]
  refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans (by simp)
  filter_upwards [ae_restrict_of_ae (n.ae (d.origin_at_zero r.traces))] with a ha
  by_cases e : a ∈ launchSet v w Λ
  · simp [e]
  have z : r.cells 0 (Spatial.back a) = 0 :=
    ha.symm.trans (origin_zero d (fun h => e (subset_closure h)))
  rw [Operation.vacant r.thermal (t:=0) (x:=a) z i,lintegral_zero_measure]

variable {r : Measurement d} {s : SI.System univ}

/-- A barrier vanishing at the physical launch has zero initial charge
for every species. The conclusion includes thermal helium. -/
theorem Global.initial (g : Global r s) (D : Set Space) (i : Fin 4)
    {χ : Space → ℝ} {N : ℝ} (h : WallBirth.Barrier (launchSet v w Λ) χ N) :
    (∫ z, χ z.2.1 ∂Gross.Tree.Kinetic.sample D s i 0) = 0 := by
  rw [g.sample_eq]
  exact integral_eq_zero_of_ae ((launch_support r D i).mono fun _ ha => (h.zero _ ha).eq_of_nhds)

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
