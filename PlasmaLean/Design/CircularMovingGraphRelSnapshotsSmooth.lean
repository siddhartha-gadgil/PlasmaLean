/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsPacked

/-! # Smooth detectors between two patch widths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


open GraphMetric.Cuts


structure SmoothDetector (R z h A : ℝ) (ψ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  range : ∀ x, ψ x ∈ Icc (0:ℝ) 1
  inner : ∀ x ∈ Transit.patch R z h, ψ x = 1
  outer : tsupport ψ ⊆ Transit.patch (R+1) z (2*h)
  nonneg : 0 ≤ A
  slope : ∀ x, ‖fderiv ℝ ψ x‖ ≤ A

theorem smooth_detector (R z : ℝ) (p : 0 < h) :
    ∃ A ψ, SmoothDetector R z h A ψ := by
  let U := ball (0:Space) (R+1) ∩ {x : Space | |x 1-z| < 2*h}
  have o : IsOpen U := isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)
  have inside : Transit.patch R z h ⊆ U := by
    rintro x ⟨hx,hy⟩
    exact ⟨closedBall_subset_ball (lt_add_one _) hx,
      (show |x 1-z| ≤ h from hy).trans_lt (by linarith)⟩
  obtain ⟨ψ,c,r,e,j⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) o
    (patch_compact R z h).isClosed inside
  have l := patch_compact (R+1) z (2*h)
  have sub : tsupport ψ ⊆ Transit.patch (R+1) z (2*h) := by
    rw [tsupport,e]
    exact closure_minimal (fun x v => ⟨ball_subset_closedBall v.1,
      (show |x 1-z| < 2*h from v.2).le⟩) l.isClosed
  have k : HasCompactSupport ψ := l.of_isClosed_subset (isClosed_tsupport _) sub
  obtain ⟨A,g⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv (by simp))
  exact ⟨A,ψ,c,fun x => r (mem_range_self x),fun x => (j x).mp,sub,
    (norm_nonneg _).trans (g 0),g⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
