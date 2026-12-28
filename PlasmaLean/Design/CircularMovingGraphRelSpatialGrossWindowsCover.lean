/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsLocal

/-! # A finite smooth resolution of the relativistic velocity ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}

/-- The same finite set of velocity centres works for every species,
every momentum cap, every underlying smooth moment and every pulse. -/
def Cover (S : Finset Space) (δ : ℝ) :=
  (∀ v ∈ S, ‖v‖ ≤ SI.light) ∧ ∀ i p, ∃ v ∈ S, SI.speed i p ∈ ball v δ

theorem exists_cover (d : 0 < δ) : ∃ S, Cover S δ := by
  classical
  let U := closedBall (0 : Space) SI.light
  have k : IsCompact U := isCompact_closedBall _ _
  obtain ⟨T,hT⟩ := k.elim_finite_subcover (fun v : U => ball (v : Space) δ)
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self d⟩)
  refine ⟨T.image Subtype.val,?_,?_⟩
  · intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    simpa only [U,mem_closedBall,dist_zero_right] using x.property
  · intro i p
    have m : SI.speed i p ∈ U := by
      simpa only [U,mem_closedBall,dist_zero_right] using SI.speed_le i p
    obtain ⟨v,hv⟩ := mem_iUnion.mp (hT m)
    obtain ⟨hv,e⟩ := mem_iUnion.mp hv
    exact ⟨v,Finset.mem_image_of_mem _ hv,e⟩

def lamp (d : 0 < δ) (v : Space) : ContDiffBump v :=
  ⟨δ/2,δ,half_pos d,half_lt_self d⟩

def tint (d : 0 < δ) (i : Fin 4) (v p : Space) : ℝ :=
  lamp d v (SI.speed i p)

theorem smooth_tint (d : 0 < δ) (i : Fin 4) (v : Space) :
    ContDiff ℝ ∞ (tint d i v) :=
  (lamp d v).contDiff.comp (SI.speed_smooth i)

theorem tint_around (d : 0 < δ) (i : Fin 4) (v : Space) : Around i (tint d i v) v δ := by
  intro p hp
  have m : SI.speed i p ∈ Function.support (lamp d v) := hp
  rw [(lamp d v).support_eq,mem_ball,dist_eq_norm] at m
  exact m.le

def total (d : 0 < δ) (i : Fin 4) (S : Finset Space) (p : Space) :=
  ∑ v ∈ S, tint d i v p

theorem Cover.positive (c : Cover S δ) (d : 0 < δ) (i : Fin 4) (p : Space) :
    0 < total d i S p := by
  obtain ⟨v,hv,hp⟩ := c.2 i p
  exact Finset.sum_pos' (fun u _ => (lamp d u).nonneg)
    ⟨v,hv,(lamp d v).pos_of_mem_ball hp⟩

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
