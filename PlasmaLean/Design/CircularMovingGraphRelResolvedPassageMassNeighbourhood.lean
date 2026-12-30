/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassDisplay
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSliceLower

/-! # A patch on which the velocity test sees a fixed amount of derivative mass -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

theorem Patch.neighbourhood (r₀ : Patch k U) (ck : Smooth k) {e : ℝ} (p : 0 < e) :
    ∃ V : Set Space, IsOpen V ∧ r₀.origin ∈ V ∧ V ⊆ k.Ω ∧
      ∀ z ∈ V, r₀.η z = 1 ∧ dist (Rapid.normal r₀.m z) (Rapid.normal r₀.m r₀.origin) < e := by
  have u : ∀ᶠ z in 𝓝 r₀.origin,
      dist (Rapid.normal r₀.m z) (Rapid.normal r₀.m r₀.origin) < e :=
    (Rapid.normal_smooth r₀.m ck).continuous.continuousAt.eventually (ball_mem_nhds _ p)
  obtain ⟨δ,pδ,g⟩ := Metric.eventually_nhds_iff.mp (r₀.one.and u)
  refine ⟨ball r₀.origin δ,isOpen_ball,mem_ball_self pδ,?_,fun _ hz => g (mem_ball.mp hz)⟩
  intro z hz
  apply k.strip_subset (half_lt_self k.positive)
  apply r₀.support
  apply subset_closure
  exact Function.mem_support.mpr ((g (mem_ball.mp hz)).1.symm ▸ one_ne_zero)

theorem Patch.slices (r₀ : Patch k U) (ck : Smooth k) {V : Set Space} (o : IsOpen V)
    (m : r₀.origin ∈ V) :
    ∃ C > (0:ℝ), ∀ {ψ κ N}, Stairs ψ κ N →
      ∀ᶠ i in atTop, ENNReal.ofReal C ≤
        ∫⁻ z in V, ENNReal.ofReal (deriv (ψ i) (r₀.m.localize k.h z)) := by
  obtain ⟨C,p,δ,q,g⟩ := slice_lower (r₀.m.regular ck.level) r₀.zero r₀.regular o m
  refine ⟨C,p,?_⟩
  intro ψ κ N s
  filter_upwards [s.limit.eventually (gt_mem_nhds q)] with i h
  exact g _ (s.regular i) (s.slope i) (fun z hz => s.left i z (hz.trans (neg_le_neg h.le)))
    (fun z hz => s.right i z (h.le.trans hz))

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
