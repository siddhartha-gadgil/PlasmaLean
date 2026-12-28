/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeRegularPaths

/-! # Velocity compactness and continuous momentum recovery on the cap -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}

def speedSet (y : SI.System W) (i : Fin 4) :=
  SI.speed i '' closedBall 0 (y.u i).R

theorem speedSet_closed (y : SI.System W) (i : Fin 4) : IsClosed (speedSet y i) :=
  ((isCompact_closedBall _ _).image (SI.speed_smooth i).continuous).isClosed

theorem zero_mem_speedSet (y : SI.System W) (i : Fin 4) : (0 : Space) ∈ speedSet y i :=
  ⟨0,mem_closedBall_self (y.u i).pos.le,by simp [SI.speed,Capped.speedField]⟩

theorem speed_invert (p : v ∈ speedSet y i) : SI.speed i (invert i v) = v := by
  obtain ⟨w,_,rfl⟩ := p
  rw [invert_speed]

theorem invert_mem (p : v ∈ speedSet y i) : invert i v ∈ closedBall 0 (y.u i).R := by
  obtain ⟨w,k,rfl⟩ := p
  rwa [invert_speed]

theorem invert_continuous (y : SI.System W) (i : Fin 4) :
    ContinuousOn (invert i) (speedSet y i) := by
  apply continuousOn_iff_isClosed.mpr
  intro T m
  refine ⟨SI.speed i '' (closedBall 0 (y.u i).R ∩ T),
    (((isCompact_closedBall _ _).inter_right m).image (SI.speed_smooth i).continuous).isClosed,?_⟩
  ext v
  constructor
  · rintro ⟨j,k⟩
    exact ⟨⟨invert i v,⟨invert_mem k,j⟩,speed_invert k⟩,k⟩
  rintro ⟨⟨w,⟨_,g⟩,rfl⟩,k⟩
  exact ⟨by rw [mem_preimage,invert_speed]; exact g,k⟩

theorem phase_cap (b : ContDiff ℝ ∞ h) (k : ∀ p, 0 ≤ h p) :
    ∀ᵐ z ∂phaseLaw D (cloud y i h), z.2.2 ∈ closedBall 0 (y.u i).R := by
  apply phase_ae (measurable_snd.snd measurableSet_closedBall) b k
  intro z
  apply (ae_map_iff measurable_prodMk_left.aemeasurable
    (measurable_snd measurableSet_closedBall)).mpr
  have m : Measurable (part (y.u i).f h z.1 z.2) :=
    ((y.u i).parts b).meas.comp (measurable_const.prodMk measurable_id)
  apply (ae_withDensity_iff m.ennreal_ofReal).mpr
  filter_upwards [ae_restrict_mem measurableSet_ball] with p j
  exact fun _ => ball_subset_closedBall j

theorem Microscopic.cap (p : Microscopic D y i h R) :
    ∀ᵐ u ∂R, ∀ᵐ t ∂volume.restrict (Icc (birth u) (death u)),
      momentum i u t ∈ closedBall 0 (y.u i).R := by
  have := p.paths.finite
  have k := phase_cap (D:=D) (y:=y) (i:=i) p.smooth p.nonneg
  rw [← p.marked] at k
  exact pathwise (G := fun z => momentum i z.2 z.1 ∈ closedBall 0 (y.u i).R)
    (ae_of_ae_map (marked_meas i).aemeasurable k)


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
