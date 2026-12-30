/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureYield
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPower
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRelease

/-! # Every prefix of the released event count in reference-volume units -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}

open Rel.Transfer PhaseData

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)
variable {t : ℝ}


theorem reference_outer (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (pl : 0 < Λ) (t : ℝ) {D : Set Space} (o : scaledOuter v.v Λ ⊆ D) :
    referenceYield x y Λ D t = Λ^3*Stability.target v.v x y t := by
  have j : scaledInner v.v Λ ⊆ scaledOuter v.v Λ := preimage_mono v.v.dom.nested
  have i : volume.real (scaledInner v.v Λ) = Λ^3*volume.real (core v.v.R v.v.z) :=
    Dilation.volume_scale pl v.v.dom.oi.measurableSet
  have k : volume.real (scaledOuter v.v Λ \ scaledInner v.v Λ) =
      Λ^3*volume.real (core v.v.S v.v.w \ core v.v.R v.v.z) :=
    Dilation.volume_scale pl (v.v.dom.oo.measurableSet.diff v.v.dom.oi.measurableSet)
  rw [referenceYield,inter_eq_right.mpr (j.trans o),inter_eq_right.mpr (sdiff_subset.trans o),
    i,k,Stability.target]
  ring

include g in
theorem Radials.released (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ (C*Λ^2)) (ht : t ∈ Icc 0 10) :
    |Stability.released v.v Λ v.a.p b₀.P U t - Stability.target v.v x y t| ≤
      eventPrice b₀ hi*C*t/Λ := by
  have k := g.burn d tr h ht (scaledOuter v.v Λ)
  rw [reference_outer x y d.length _ Subset.rfl,
    Stability.burn_union d.length (Operation.cells_of_traces b₀.box tr) _ _ ht] at k
  have a := normalize_area d.length (K:=eventPrice b₀ hi*C*t) (k.trans_eq (by ring))
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 3 d.length.ne')] at a
  exact a

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
