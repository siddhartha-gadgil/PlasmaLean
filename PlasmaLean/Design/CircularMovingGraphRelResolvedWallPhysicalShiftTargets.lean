/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftJoint
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSkinMarks

/-! # The two launch tori and both plasma faces as internal detectors -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

open Fast

def targets (v : Device τ β) (Λ : ℝ) :=
  expand (SI.light * Λ) (firstMark v) ∪ expand (SI.light * Λ) (secondMark v) ∪
    expand (SI.light * Λ) (faces v)

theorem target_scale (v : Device τ β) (p : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∃ A > (0 : ℝ), Tube δ A (targets v Λ) :=
  tube_of_linear (Skin.all_targets v (mul_pos light_pos p))

theorem Tube.mono {V : Set Space} (u : Tube δ A U) (j : V ⊆ U) : Tube δ A V := by
  intro r h
  have e := u r h
  have s := thickening_subset_of_subset r j
  exact ⟨(measureReal_mono s e.2).trans e.1,ne_top_of_le_ne_top e.2 (measure_mono s)⟩

theorem targets_closed (v : Device τ β) (Λ : ℝ) : IsClosed (targets v Λ) := by
  have h (R : Set Space) (k : IsCompact R) : IsClosed (expand (SI.light * Λ) R) :=
    k.isClosed.preimage (show Continuous (Dilation.back (SI.light * Λ)) by
      unfold Dilation.back
      fun_prop)
  exact ((h _ v.pair.one.emb.periodicTorus.isCompact_range_torusMap).union
    (h _ v.pair.two.emb.periodicTorus.isCompact_range_torusMap)).union
      (h _ (LaunchStress.faces_compact v))

def Readings (Q : Fin 4 → Measure Book) (U : Set Space) (N L p : ℝ) :=
  impact Q U N ≤ p ∧ WallArrival.specific Q U N ≤ Fusion.keV * L * p

theorem Survey.on_targets {r : Physical d L hi α K} (m : Survey r δ l η)
    (s : Tube δ A (targets v Λ))
    (q : ∀ i, Process (domain b.R Λ) r.system i (Q i)) :
    Readings Q (targets v Λ) (count x J ε w Λ S) L (price b S w Λ L δ A * η) ∧
    ∀ V ⊆ targets v Λ, IsClosed V →
      Readings Q V (count x J ε w Λ S) L (price b S w Λ L δ A * η) := by
  have e (V) (h : V ⊆ targets v Λ)  :=
    (m Q q).2 A V (s.mono h)
  refine ⟨?_,?_⟩
  · obtain ⟨a,g⟩ := (m Q q).2 A _ s
    exact ⟨a,g (targets_closed ..)⟩
  intro V h c
  obtain ⟨a,g⟩ := e V h
  exact ⟨a,g c⟩

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
