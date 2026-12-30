/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerProtected
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactEnds

/-! # Compact protected windows for the core indicators -/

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

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

/-- Smooth approximations using a common compact support. -/
structure Window (A B : Set Space) (χ : ℕ → Space → ℝ) : Prop where
  compact : IsCompact B
  core : A ⊆ B
  smooth : ∀ n, ContDiff ℝ ∞ (χ n)
  bounded : ∀ n x, χ n x ∈ Icc (0:ℝ) 1
  vanishes : ∀ n x, x ∉ B → χ n x = 0 ∧ fderiv ℝ (χ n) x = 0
  tends : ∀ x ∉ frontier A,
    Tendsto (fun n => χ n x) atTop (𝓝 (A.indicator (fun _ => (1:ℝ)) x))

theorem window {O : Set Space} (a : Cuts.Regular A) (o : IsOpen O) (h : closure A ⊆ O) :
    ∃ B ⊆ O, ∃ χ : ℕ → Space → ℝ, Window A B χ := by
  obtain ⟨d,p,b⟩ := a.bd.isCompact_closure.exists_cthickening_subset_open o h
  let e := fun n : ℕ => d * (1/((n:ℝ)+1))
  have j (n : ℕ) : 0 < e n := by unfold e; positivity
  have t : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul d
  refine ⟨_,b,fun n => fraction (e n) A,a.bd.isCompact_closure.cthickening,?_,
    fun n => smooth_fraction a.bd (j n),fun n => Mollifier.range (j n) A,?_,?_⟩
  · intro x m
    exact thickening_subset_cthickening d _ (mem_thickening_iff.mpr
      ⟨x,subset_closure m,by simpa using p⟩)
  · intro n x w
    have l : e n ≤ d := mul_le_of_le_one_right p.le
      (by rw [one_div]; exact inv_le_one_of_one_le₀ (by simp))
    have g : x ∉ thickening (e n) A := by
      intro v
      obtain ⟨y,k,u⟩ := mem_thickening_iff.mp v
      exact w (thickening_subset_cthickening d _ (mem_thickening_iff.mpr
        ⟨y,subset_closure k,u.trans_le l⟩))
    exact ⟨fraction_outside (j n) a.op.measurableSet (fun y i k =>
      g (mem_thickening_iff.mpr ⟨y,k,by rw [dist_comm]; exact mem_ball.mp i⟩)),
      SurfaceExit.fderiv_off (j n) a.op.measurableSet g⟩
  · intro x w
    apply tendsto_const_nhds.congr'
    by_cases k : x ∈ A
    · obtain ⟨r,u,v⟩ := Metric.mem_nhds_iff.mp (a.op.mem_nhds k)
      filter_upwards [t.eventually (gt_mem_nhds u)] with n l
      rw [indicator_of_mem k,fraction_inside (j n) ((ball_subset_ball l.le).trans v)]
    have q : x ∈ (closure A)ᶜ := by
      rw [a.op.frontier_eq] at w
      exact fun m => w ⟨m,k⟩
    obtain ⟨r,u,v⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds q)
    filter_upwards [t.eventually (gt_mem_nhds u)] with n l
    rw [indicator_of_notMem k,fraction_outside (j n) a.op.measurableSet
      (((ball_subset_ball l.le).trans v).trans (compl_subset_compl.mpr subset_closure))]

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
