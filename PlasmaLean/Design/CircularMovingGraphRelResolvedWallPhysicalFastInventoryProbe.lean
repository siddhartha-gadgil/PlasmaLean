/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryReadings
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedMoment
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryPrice

/-! # Continuous measurements of a local momentum integral on phase L² -/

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
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}


namespace Inventory

variable {A : Set Space} {g : Species.Momentum → ℝ}

/-- A fixed spatial window and a momentum test define a bounded functional
on the phase Hilbert space. -/
structure Probe (A : Set Space) (g : Species.Momentum → ℝ) where
  op : RelJump.Square →L[ℝ] ℝ
  apply : ∀ f : RelJump.Square, op f = ∫ z in A, Charged.moment f g z

theorem probe (a : MeasurableSet A) (b : volume A ≠ ⊤) (h : MemLp g 2 Species.μ) :
    Nonempty (Probe A g) := by
  let w := A.indicator (fun _ => (1:ℝ))
  have m : MemLp w 2 volume := memLp_indicator_const _ a.nullMeasurableSet _ (Or.inr b)
  let G := fun z : Species.Phase => w z.1 * g z.2
  have j : MemLp G 2 Species.ν := by
    have l : AEStronglyMeasurable G Species.ν :=
      m.aestronglyMeasurable.comp_fst.mul h.aestronglyMeasurable.comp_snd
    apply (memLp_two_iff_integrable_sq l).mpr
    simpa only [G,mul_pow] using m.integrable_sq.mul_prod h.integrable_sq
  refine ⟨innerSL ℝ (j.toLp G),?_⟩
  intro f
  have q : Integrable (fun z => f z * G z) Species.ν := (Lp.memLp f).integrable_mul j
  change ⟪j.toLp G,f⟫ = _
  rw [L2.inner_def]
  trans ∫ z, f z * G z ∂Species.ν
  · apply integral_congr_ae
    filter_upwards [j.coeFn_toLp] with z e
    rw [Real.inner_apply,e,mul_comm]
  rw [integral_prod _ q,← integral_indicator a]
  apply integral_congr_ae
  filter_upwards with z
  by_cases e : z ∈ A
  · simp [G,w,indicator_of_mem e,Charged.moment]
  simp [G,w,indicator_of_notMem e]

theorem Probe.estimate (o : Probe A g) {F : Species.Phase → ℝ} (l : Bound F η) :
    |∫ z in A, Charged.moment F g z| ≤ ‖o.op‖*η := by
  let f := l.mem.toLp F
  have e : (∫ z in A, Charged.moment F g z) = o.op f := by
    rw [o.apply]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod l.mem.coeFn_toLp)] with z q
    apply integral_congr_ae
    filter_upwards [q] with p j
    exact congrArg (fun t => t * g p) j.symm
  rw [e,← Real.norm_eq_abs]
  have a : ‖f‖ ≤ η := by simpa only [f,Lp.norm_toLp,Angular.size] using l.le
  exact (o.op.le_opNorm f).trans (mul_le_mul_of_nonneg_left a (norm_nonneg _))

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
