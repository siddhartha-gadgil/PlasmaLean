/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicDaughters
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicReset
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicReference

/-! # A homogeneous comparison cell for a smooth isotropic launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : Fin 6 → Space → ℝ} {V : ℝ → Cell}

theorem Track.six (r : Track b s P Q u V) (w : Windows s) :
    ∀ i, ∃ F, Packet V i F ∧ Invariant F := by
  intro i
  fin_cases i
  · exact ⟨_,r.d_packet,r.d_radial⟩
  · exact ⟨_,r.t_packet,r.t_radial⟩
  · exact r.electrons w
  · exact r.ash
  · exact r.fast w
  · exact r.neutral

variable {R L N e : ℝ}

/-- The choice of smooth spherical windows is independent of the launch.
The cap is that of the source, without the electric-work enlargement. -/
theorem of_windows (a : Rel.Kernel.Preparation) (seed : Seed (charges e))
    (sm : ∀ i, ContDiff ℝ 1 (fun p => seed.val (i,p)))
    (inv : ∀ i x y, ‖x‖ = ‖y‖ → seed.val (i,x) = seed.val (i,y))
    (cap : ∀ y, y.2 ∉ closedBall (0:Space) Q → seed.val y = 0)
    (box : ∀ y, seed.val y ≤ P.A) (pos : 0 ≤ Q) (le : Q ≤ L)
    (w : Windows s) (budget : P.A+10*N ≤ s.v.M)
    (src : Mild.Source (charges e) 10 (P.loss+shift P) P.A N Q
      (combined P (s.theta a.p) (s.gain a.p P))) :
    ∃ F V, ReferenceCell a s P 10 L F V ∧
      (∀ i x, F i (0,x) = seed.val (i,x)) ∧
      ∀ i t, t ∈ Icc (0:ℝ) 10 → ∀ x, Q < ‖x‖ → F i (t,x) = 0 := by
  obtain ⟨W,r⟩ := track (b:=a.p) (s:=s) seed sm inv cap box budget src
  obtain ⟨F,d,j,k⟩ := assemble r pos le (r.six w)
  exact ⟨F,W,d,j,k⟩

/-- On every seed in this class the actual six-slot gated evolution supplies
a spherical classical comparison up to time ten. -/
theorem reference (a : Rel.Kernel.Preparation) (seed : Seed (charges e))
    (sm : ∀ i, ContDiff ℝ 1 (fun p => seed.val (i,p)))
    (inv : ∀ i x y, ‖x‖ = ‖y‖ → seed.val (i,x) = seed.val (i,y))
    (cap : ∀ y, y.2 ∉ closedBall (0:Space) Q → seed.val y = 0)
    (box : ∀ y, seed.val y ≤ P.A) (pos : 0 ≤ Q) (le : Q ≤ L)
    (mp : 0 ≤ P.A+10*N) (hi : Collision.A+7000 ≤ R)
    (src : Mild.Source (charges e) 10 (P.loss+shift P) P.A N Q
      (combined P ((Sensors.radial (P.A+10*N) mp R hi).theta a.p)
        ((Sensors.radial (P.A+10*N) mp R hi).gain a.p P))) :
    ∃ F V, ReferenceCell a (Sensors.radial (P.A+10*N) mp R hi) P 10 L F V ∧
      (∀ i x, F i (0,x) = seed.val (i,x)) ∧
      ∀ i t, t ∈ Icc (0:ℝ) 10 → ∀ x, Q < ‖x‖ → F i (t,x) = 0 :=
  of_windows a seed sm inv cap box pos le (windows _ mp R hi) le_rfl src

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
