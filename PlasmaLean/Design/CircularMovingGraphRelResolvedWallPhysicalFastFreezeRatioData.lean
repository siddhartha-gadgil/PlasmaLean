/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioMeter

/-! # Tests depending only on the geometry before physical rescaling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



open Width
variable {Q I R : ℝ}

/-- Local, nondynamical constraints on the two transition collars. -/
structure FaceTest (J : Gaps u) (M r R : ℝ) : Prop where
  stress : M*r ≤ 1/128
  split : Apart v r
  core : JumpBudget (inside v) J.F r 6.4
  shell : JumpBudget (outsideRegion v) J.G r 5.9
  roll : Rolling (outsideRegion v) R
  thin : 200*r ≤ R

theorem FaceTest.quiet (a : FaceTest J M (w/Λ) R) (d : Loaded b W S w Λ) :
    Quiet d (outsideRegion v)ᶜ :=
  exterior_quiet d a.stress a.split a.shell a.roll a.thin

theorem FaceTest.ceiling (a : FaceTest J M (w/Λ) R) (d : Loaded b W S w Λ) :
    FuelLimit d (129/128) :=
  full_fuel d a.stress a.split a.core a.shell

/-- Gain pays for the startup cost of every added electron. The permitted
amount depends on the specified target Q. -/
def GainCut (v : Device τ β) (W : Set Space) (Q : ℝ) :=
  Q * addedStock v W < (16.786-Q) * regularStock v W +
    1.501 * volume.real (innerCell v W)

/-- The separate self-heating requirement uses only the *inner* volume
for fast-ion deposition and a small charge for the extra inventory. -/
def HeatCut (v : Device τ β) (W : Set Space) (I : ℝ) :=
  0.00004 * addedStock v W + I * insideVolume v W < 0.01106 * regularStock v W

theorem FaceTest.gain_margin (a : FaceTest J M (w/Λ) R) (d : Loaded b W S w Λ)
    (y : Zone v.a c 0.9) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (q : 0 ≤ Q) (g : GainCut v W Q) :
    Q * (50 * inventorySize x J ε w Λ S) <
      17589 * referenceYield x y Λ (expand Λ W)ᶜ 10 := by
  have h := stock_cost (a.ceiling d) (a.quiet d) bw mw
  obtain ⟨j,k⟩ := Width.normalize x y d.length mw
  rw [j] at h
  rw [k]
  have p := pow_pos d.length 3
  have b := guaranteed_yield x y W
  rw [worth_eq] at b
  rw [GainCut] at g
  linarith only [mul_le_mul_of_nonneg_left h q,
    mul_le_mul_of_nonneg_left b p.le,mul_lt_mul_of_pos_left g p]

theorem FaceTest.heat_margin (a : FaceTest J M (w/Λ) R) (d : Loaded b W S w Λ)
    (y : Zone v.a c 0.9) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (g : HeatCut v W I) :
    0.00004 * inventorySize x J ε w Λ S + Λ^3 * (I * insideVolume v W) <
      0.0111 * referenceStock v Λ (expand Λ W)ᶜ := by
  have h := stock_cost (a.ceiling d) (a.quiet d) bw mw
  have j := (Width.normalize x y d.length mw).1
  rw [j] at h ⊢
  rw [HeatCut] at g
  linarith only [h,mul_lt_mul_of_pos_left g (pow_pos d.length 3)]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
