/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningWeak

/-! # Closing the angular estimate at individual times -/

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

open Pulse.Every Discrepancy.Rays

/-- Approximation from earlier times preserves the error at the
prescribed time, without an exceptional set of detector times. -/
theorem opening_closed (d : Loaded b W S w Λ) (p : ∀ i, 0 ≤ α i)
    {X : Species.Phase → ℝ} {A : Weight → ℝ → ℝ}
    (i : Integrable X Species.ν) (m : MemLp X 2 Species.ν)
    (c : ∀ φ, Test φ → (∀ j, ContDiff ℝ 2 (φ j)) → ContinuousOn (A φ) (Icc 0 10))
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 10)
    (a : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) t),
      ∃ f, Every.Slice X A s f ∧
        Bound (f - spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α s) η) :
    ∃ f, Every.Slice X A t f ∧
      Bound (f - spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t) η := by
  let D := {s | s ∈ Ioo 0 t →
    ∃ f, Every.Slice X A s f ∧
      Bound (f - spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α s) η}
  have k : Dense D := Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp a)
  have cl : t ∈ closure (Ioo 0 t ∩ D) := by
    have l : t ∈ closure (Ioo 0 t) := by
      rw [closure_Ioo ht.1.ne]
      exact right_mem_Icc.mpr ht.1.le
    refine closure_minimal (s:=Ioo 0 t) ?_ isClosed_closure l
    intro x hx
    rw [_root_.mem_closure_iff]
    intro U op u
    obtain ⟨y, ⟨j, m⟩, r⟩ := k.inter_open_nonempty _ (op.inter isOpen_Ioo) ⟨x, u, hx⟩
    exact ⟨y, j, m, r⟩
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.mp cl
  choose g ag hg using fun n => (ha n).2 (ha n).1
  obtain ⟨z, hz, u, mu, hu, tend⟩ := Stability.extract m
    (fun n => (ag n).meas) (fun n => (ag n).bound)
  have lm := lim.comp hz.tendsto_atTop
  have j (n) : (a ∘ z) n ∈ Icc (0 : ℝ) 10 :=
    ⟨(ha _).1.1.le, (ha _).1.2.le.trans ht.2⟩
  have h := close_test i c (Ioc_subset_Icc_self ht)
    j (g := g ∘ z) (fun n => ag _) lm tend
  have b : MemLp u 2 Species.ν := m.mono' mu.aestronglyMeasurable
    (hu.mono fun _ k => (Real.norm_of_nonneg k.1).trans_le k.2)
  refine ⟨u, ⟨mu, hu, h⟩,
    Opening.close d.profile.data p lm (fun n => (j n).1) ht.1.le b
      (g := g ∘ z) ?_ (Eventually.of_forall fun n => hg _)⟩
  intro φ y w
  have q : MemLp φ 2 Species.ν := y.memLp_of_hasCompactSupport w
  simpa only [mul_comm] using tend φ q

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
