/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeRead

/-! # From compact-test convergence to the phase norm on typical slices -/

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
open Onset

variable (r : Physical d L hi α K)

abbrev observations :=
  Every.outputs v.a.p b.P masses (charges (chargeUnit ε)) (fun i t => α i / t ^ 3) L
    r.evolution.g d.profile.data.total (field v d.width d.length)
    (v.H ∘ Dilation.back Λ) r.evolution.J

abbrev Frame (t : ℝ) (f : Species.Phase → ℝ) :=
  Every.Slice (Every.envelope b.P (b.P.A + 10 * b.N) (Λ * b.R + 10) L)
    r.observations t f

theorem frame_mem {t : ℝ} {f : Species.Phase → ℝ} (a : r.Frame t f) :
    MemLp f 2 Species.ν :=
  (Every.env_lp _ b.box _ _ 2).mono' a.meas.aestronglyMeasurable
    (a.bound.mono fun _ j => (Real.norm_of_nonneg j.1).trans_le j.2)

theorem weak_frames :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 10), ∃ f, r.Frame t f ∧
      Onset.tested (fun n => ⇑((r.evolution.run (r.evolution.z n)).f t)) f := by
  filter_upwards [Every.good r.evolution.whole b.box, r.sampled_runs,
    r.evolution.sample.allTimes, ae_restrict_mem measurableSet_Ioc] with t z p u g
  obtain ⟨f, a, c⟩ := z
  have j := r.frame_mem a
  have h (n : ℕ) := Onset.l1_box ((r.evolution.run n).full.evolution.box t
    (Ioc_subset_Icc_self g))
  refine ⟨f, a, weak_slice j ?_ p (Eventually.of_forall fun n => h (r.evolution.z n)) u⟩
  filter_upwards [c] with x v i
  have q := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod v) i
  filter_upwards [q, cropped_slot r.evolution.sample.bound L (WithLp.toLp 2 (t, x)) i]
    with p m l
  exact m.symm.trans l

theorem typical (g : Fast.RadialTrial χ) (p : 0 < τ₀)
    (bound : ∀ᶠ n in atTop, ∀ t ∈ Icc τ₀ (10 : ℝ),
      Bound (Angular.discrepancy (r.evolution.run n).f χ t) η) :
    ∀ᵐ t ∂volume.restrict (Ioo τ₀ (10 : ℝ)), ∃ f,
      r.Frame t f ∧ Bound (f - eval χ t) η := by
  have a : Ioo τ₀ (10 : ℝ) ⊆ Ioc 0 10 :=
    fun _ ht => ⟨p.trans ht.1, ht.2.le⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset a r.weak_frames,
    ae_restrict_mem measurableSet_Ioo] with t u ht
  obtain ⟨f, m, q⟩ := u
  refine ⟨f, m, Fast.weak_trial_bound g.test tendsto_const_nhds (r.frame_mem m) q ?_⟩
  exact (r.evolution.sample.mono.tendsto_atTop.eventually bound).mono
    fun _ h => h t (Ioo_subset_Icc_self ht)

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
