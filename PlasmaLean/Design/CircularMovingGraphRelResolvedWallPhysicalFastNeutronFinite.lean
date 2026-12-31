/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronRateFlux

/-! # Actual source integrability independently of any scattering threshold -/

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

theorem source_finite (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i)
    (f : L ≤ F) :
    ∃ Z : ℝ → RelJump.Square, IntegrableOn Z (Ioc 0 10) ∧
      ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s) := by
  obtain ⟨Z,g,m⟩ := Charged.actual_source r n f
  obtain ⟨a⟩ := b.source F hi
  obtain ⟨C,p,l⟩ := costAt b L hi
  let E := Every.envelope b.P (b.P.A+10*b.N) (Λ*b.R+10) L
  have h : MemLp E 2 Species.ν := Every.env_lp b.P b.box _ _ 2
  have i : IntegrableOn (fun _ => C * size E) (Ioc (0:ℝ) 10) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ⟨Z,i.mono' g.aestronglyMeasurable ?_,m⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t k
  have j := Ioc_subset_Icc_self k
  obtain ⟨X,x,q,y,w⟩ := frame r n j
  have H : Charged.Population b L X :=
    ⟨q,y,w.mono fun z e => by
      rw [e]
      exact ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩⟩
  obtain ⟨D,b₁⟩ := H.spectrum a
  have u : Z t = D := (m t j).unique (by
    filter_upwards [H.spectrum_at a f b₁,w] with z u e
    rwa [e] at u)
  have o : Bound (⇑X) (size E) := ⟨q,ENNReal.toReal_mono h.eLpNorm_ne_top
    (eLpNorm_mono_ae q.aestronglyMeasurable (x.bound.mono fun _ j =>
      (Real.norm_of_nonneg j.1).trans_le (j.2.trans (Real.le_norm_self _))))⟩
  have B := collision_cost l p a q y o 0
  rw [sub_self,show size 0 = 0 by simp [size],mul_zero,add_zero] at B
  rw [u]
  exact (B.congr b₁.symm).le

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
