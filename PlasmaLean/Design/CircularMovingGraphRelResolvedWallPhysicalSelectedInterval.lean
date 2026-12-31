/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalCloseFrame
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalSelectedBound

/-! # Species-restricted phase estimates at arbitrary observation times -/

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

namespace Fast


theorem selected_interval (A₀ : Set (Fin 6)) {X : Species.Phase → ℝ} {A : Weight → ℝ → ℝ}
    (trial : Test χ) (p : 0 < τ₀) (l : τ₀ < 10)
    (i : Integrable X Species.ν) (m : MemLp X 2 Species.ν)
    (c : ∀ φ, Test φ → (∀ j, ContDiff ℝ 2 (φ j)) → ContinuousOn (A φ) (Icc 0 10))
    (a : ∀ᵐ t ∂volume.restrict (Ioo τ₀ (10 : ℝ)),
      ∃ f, Every.Slice X A t f ∧ Bound ((Mild.marked A₀).indicator (f - eval χ t)) η)
    {t : ℝ} (ht : t ∈ Icc τ₀ 10) :
    ∃ f, Every.Slice X A t f ∧ Bound ((Mild.marked A₀).indicator (f - eval χ t)) η := by
  classical
  let D := {s | s ∈ Ioo τ₀ 10 →
    ∃ f, Every.Slice X A s f ∧ Bound ((Mild.marked A₀).indicator (f - eval χ s)) η}
  have d : Dense D := Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp a)
  have cl : t ∈ closure (Ioo τ₀ 10 ∩ D) := by
    have l : t ∈ closure (Ioo τ₀ 10) := by rw [closure_Ioo l.ne]; exact ht
    refine closure_minimal (s:=Ioo τ₀ 10) ?_ isClosed_closure l
    intro x hx
    rw [_root_.mem_closure_iff]
    intro U op u
    obtain ⟨y, ⟨j, m⟩, k⟩ := d.inter_open_nonempty _ (op.inter isOpen_Ioo) ⟨x, u, hx⟩
    exact ⟨y, j, m, k⟩
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.mp cl
  choose g ag hg using fun n => (ha n).2 (ha n).1
  obtain ⟨z, hz, u, mu, hu, tend⟩ := Stability.extract m
    (fun n => (ag n).meas) (fun n => (ag n).bound)
  have lm := lim.comp hz.tendsto_atTop
  have j (n) : (a ∘ z) n ∈ Icc (0 : ℝ) 10 :=
    ⟨(p.trans (ha _).1.1).le, (ha _).1.2.le⟩
  have h := close_test i c (show t ∈ Icc (0 : ℝ) 10 from ⟨p.le.trans ht.1, ht.2⟩)
    j (g := g ∘ z) (fun n => ag _) lm tend
  have b : MemLp u 2 Species.ν := m.mono' mu.aestronglyMeasurable
    (hu.mono fun _ k => (Real.norm_of_nonneg k.1).trans_le k.2)
  refine ⟨u, ⟨mu, hu, h⟩, selected_bound A₀ trial lm b (g := g ∘ z) ?_
    (Eventually.of_forall fun n => hg _)⟩
  intro φ y w
  have q : MemLp φ 2 Species.ν := y.memLp_of_hasCompactSupport w
  simpa only [mul_comm] using tend φ q

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
