/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedClearance
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVesselVacuum

/-! # Transform of the weak Maxwell field in kinetic length units -/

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
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem transform (q : ToriClear v W w Λ) (t μ φ ψ : ℝ) (p : 0 < μ) :
    EmbeddedCurrentFreeTransform μ (d.magneticAt t)
      {⟨Λ • v.pair.R,Λ • v.pair.z,v.u₁.ι,φ⟩,⟨Λ • v.pair.S,Λ • v.pair.w,v.u₂.ι,ψ⟩} 0 (1/3) := by
  apply transform_local (d.initial.transform μ φ ψ p)
  intro s i x
  have h : EqOn (LaunchStress.magnetic v w Λ) (d.magneticAt t) (shield v W w Λ) :=
    fun _ k => (d.quiet_fields t k).2.symm
  apply h.eventuallyEq_of_mem
  apply shield_open.mem_nhds
  rcases i with rfl|i
  · exact (q.first (mem_range_self x)).2
  have e : s = ⟨Λ • v.pair.S,Λ • v.pair.w,v.u₂.ι,ψ⟩ := i
  subst s
  exact (q.second (mem_range_self x)).2

/-- Intrinsic form for any continuous local representative of the
same Maxwell field, avoiding any choice on a null surface. -/
theorem reading_transform (cover : Covers b y) (g : d.evolution.Traced z)
    (sg : Sample.Singular L rate) (q : ToriClear v W w Λ) {t : ℝ} (ht : t ∈ Icc 0 10)
    {B : Space → Space} (c : ContinuousOn B (shieldInner v W w Λ))
    (ae : ∀ᵐ a ∂volume.restrict (shieldInner v W w Λ), B a =
      readB (forced (field v d.width d.length) (fun s => -d.evolution.J s) t a) +
        v.H (Dilation.back Λ a)) (μ φ ψ : ℝ) (p : 0 < μ) :
    EmbeddedCurrentFreeTransform μ B
      {⟨Λ • v.pair.R,Λ • v.pair.z,v.u₁.ι,φ⟩,⟨Λ • v.pair.S,Λ • v.pair.w,v.u₂.ι,ψ⟩} 0 (1/3) := by
  have eq := d.reading_eq cover g sg ht (d.inner_vacuum t) c ae
  apply transform_local (d.transform q t μ φ ψ p)
  intro s i x
  apply eq.symm.eventuallyEq_of_mem
  apply shieldInner_open.mem_nhds
  rcases i with rfl|i
  · exact q.first (mem_range_self x)
  have e : s = ⟨Λ • v.pair.S,Λ • v.pair.w,v.u₂.ι,ψ⟩ := i
  subst s
  exact q.second (mem_range_self x)
end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
