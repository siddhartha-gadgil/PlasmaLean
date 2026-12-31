/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronHeat
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventorySplit

/-! # Reference bounds for neutron escape fractions -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

open Charged
variable {r : Physical d L hi α K} {D : ℝ} {U : Set Space}

theorem reference_upper (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (Λ : ℝ) (U : Set Space) (p : t ∈ Icc (0:ℝ) 10) :
    referenceRate x y Λ U t ≤ 0.00652 * referenceStock v Λ U := by
  have j : (Rel.Kernel.rates x.fit v.a.ht x.d).rate t ≤ 0.00652 * 1 :=
    (x.rate_scaled p).2.le
  have k : (Rel.Kernel.rates y.fit v.a.ht y.d).rate t ≤ 0.00652 * 0.9 :=
    (y.rate_scaled p).2.le
  have a : 0 ≤ volume.real (U ∩ scaledInner v.v Λ) := measureReal_nonneg
  have b : 0 ≤ volume.real (U ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ)) := measureReal_nonneg
  unfold referenceRate referenceStock
  linarith only [mul_le_mul_of_nonneg_left j a,mul_le_mul_of_nonneg_left k b,b]

theorem reference_lower (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (Λ : ℝ) (U : Set Space) (p : t ∈ Icc (0:ℝ) 10) :
    0.00466 * referenceStock v Λ U * t ≤ referenceYield x y Λ U t := by
  have a : 0 ≤ volume.real (U ∩ scaledInner v.v Λ) := measureReal_nonneg
  have b : 0 ≤ volume.real (U ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ)) := measureReal_nonneg
  unfold referenceYield referenceStock
  linarith only [mul_le_mul_of_nonneg_left (x.burn_floor p) a,
    mul_le_mul_of_nonneg_left (y.burn_floor p) b,mul_nonneg a p.1,mul_nonneg b p.1]

theorem readings_lower (o : Charged.Readings r y η) (p : t ∈ Icc (0:ℝ) 10) :
    (0.00466 * referenceStock v Λ (expand Λ W)ᶜ - η) * t ≤
      Stability.burn v.a.p b.P r.cells univ t := by
  have g := (abs_le.mp (o.burn Subset.rfl p)).1
  have l := Charged.burn_mono r (subset_univ (expand Λ W)ᶜ) p
  linarith only [g,l,reference_lower x y Λ (expand Λ W)ᶜ p]

def ceiling (v : Device τ β) (W : Set Space) (Λ : ℝ) :=
  0.00652 * referenceStock v Λ (expand Λ W)ᶜ + 0.676 * volume.real (expand Λ W)

theorem readings_upper (o : Charged.Readings r y η) (mw : MeasurableSet W)
    (v₀ : volume (expand Λ W) ≠ ⊤) (p : t ∈ Icc (0:ℝ) 10) :
    Stability.count v.a.p b.P r.cells univ t ≤ ceiling v W Λ + η := by
  have m : MeasurableSet (expand Λ W) := mw.preimage (by fun_prop)
  have j := Operation.events_meter (P:=b.P) (L:=L) v.a.p b.box
  have g := Charged.meter_space r j t
  have a : (∫ z in expand Λ W, Operation.events v.a.p b.P (r.cells t z)) ≤
      ∫ _ in expand Λ W, (0.676:ℝ) :=
    integral_mono g.integrableOn (integrableOn_const v₀)
      fun z => Inventory.event_le v.a.p (r.packed_cells.packed t z) b.compatible.2.2.2.1
  rw [setIntegral_const,smul_eq_mul] at a
  have u := (abs_le.mp (o.count Subset.rfl p)).2
  unfold Stability.count at u ⊢
  rw [setIntegral_univ,← integral_add_compl m g]
  unfold ceiling
  linarith only [a,u,reference_upper x y Λ (expand Λ W)ᶜ p]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
