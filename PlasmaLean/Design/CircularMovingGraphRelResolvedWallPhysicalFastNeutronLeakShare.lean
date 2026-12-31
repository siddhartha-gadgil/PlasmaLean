/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronLeakBurn

/-! # Fraction of whole-space fusion events represented inside a launch enclosure -/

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

def stock (v : Device τ β) (W : Set Space) (Λ : ℝ) :=
  referenceStock v Λ (expand Λ W)ᶜ

def short (v : Device τ β) (W : Set Space) (Λ δ t : ℝ) : Prop :=
  δ * ceiling v W Λ ≤ 0.0095 * 0.00466 * stock v W Λ * t

theorem short.lag {δ : ℝ} (g : short v W Λ δ t) (p : 0 < t)
    (f : 0 < stock v W Λ) : δ < t := by
  by_contra! k
  have l := mul_le_mul_of_nonneg_right
    (show 0.00652 * stock v W Λ ≤ ceiling v W Λ from
      le_add_of_nonneg_right (mul_nonneg (by norm_num) measureReal_nonneg)) (p.le.trans k)
  unfold short at g
  linarith only [l,g,mul_pos f p,mul_le_mul_of_nonneg_left k f.le]

theorem share (o : Charged.Readings r y (0.000001 * stock v W Λ))
    (m : MeasurableSet W) (l : volume (expand Λ W) ≠ ⊤)
    (a : MeasurableSet A) (j : scaledOuter v.v Λ ⊆ A) (u : expand Λ W ⊆ A)
    (f : 0 < stock v W Λ) (p : t ∈ Ioc (0:ℝ) 10)
    {δ : ℝ} (e : 0 ≤ δ) (g : short v W Λ δ t) :
    0.004659 * stock v W Λ * t ≤ Stability.burn v.a.p b.P r.cells univ t ∧
    0.99 * Stability.burn v.a.p b.P r.cells univ t <
      Stability.burn v.a.p b.P r.cells A (t-δ) := by
  have h : t - δ ∈ Icc (0:ℝ) t :=
    ⟨sub_nonneg.mpr (g.lag p.1 f).le,sub_le_self _ e⟩
  have i := exterior o a j u (Icc_subset_Icc_right p.2 h)
  have z := recent o m l (Ioc_subset_Icc_self p) h
  have s := readings_lower o (Ioc_subset_Icc_self p)
  change (0.00466 * stock v W Λ - _) * _ ≤ _ at s
  unfold short at g
  constructor
  · linarith only [s]
  linarith only [s,i,z,g,mul_pos f p.1]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
