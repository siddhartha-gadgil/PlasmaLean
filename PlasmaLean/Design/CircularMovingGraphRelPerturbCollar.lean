/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbNonzero
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothAway
public import PlasmaLean.Design.CircularMovingGraphWallScale

/-! # A positive-volume perturbation in a unit collar of the pressure interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

open CoilControl PhaseData MaxwellGroup

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {Λ ε : ℝ} {b : Space} {w w' : Total}

/-- Exactly the unit collar of both dilated pressure fronts. -/
abbrev collar (v : TraceVacuum l j A B D E) (Λ : ℝ) : Set Space :=
  cthickening 1 (frontier (Dilation.back Λ ⁻¹' core v.R v.z) ∪
    frontier (Dilation.back Λ ⁻¹' core v.S v.w))

theorem collar_meas (v : TraceVacuum l j A B D E) (Λ : ℝ) :
    MeasurableSet (collar v Λ) := isClosed_cthickening.measurableSet

theorem collar_pos (pl : 0 < Λ) (i : (core v.R v.z).Nonempty) :
    0 < volume (collar v Λ ∩ Dilation.back Λ ⁻¹' core v.R v.z) := by
  have op := v.dom.oi.preimage (show Continuous (Dilation.back Λ) by
    unfold Dilation.back; fun_prop)
  obtain ⟨x,hx⟩ := i
  have h : Λ • x ∈ Dilation.back Λ ⁻¹' core v.R v.z := by
    rw [mem_preimage,Dilation.back,inv_smul_smul₀ pl.ne']
    exact hx
  obtain ⟨u,hu⟩ := nonempty_frontier_iff.mpr
    ⟨⟨_,subset_closure h⟩,(Dilation.scale_compact pl v.dom.ci).ne_univ⟩
  have f := frontier_closure_subset hu
  obtain ⟨y,hy,m⟩ := mem_closure_iff_nhds.mp f.1 _ (ball_mem_nhds u zero_lt_one)
  refine ((isOpen_ball.inter op).measure_pos volume ⟨y,hy,m⟩).trans_le (measure_mono ?_)
  exact fun z hz => ⟨mem_cthickening_of_dist_le z u 1 _ (Or.inl f)
    (mem_ball.mp hz.1).le,hz.2⟩

/-- A radius-13 clearance protects all radius-12 launch data, without a
separate smoothness or separation constant for the two interfaces. -/
theorem disjoint_collar (clear : closedBall b 13 ⊆ Dilation.back Λ ⁻¹' away v) :
    Disjoint (ball b 12) (collar v Λ) := by
  refine disjoint_left.mpr ?_
  intro z hz hc
  have j : 1 < 13-dist z b := by linarith [mem_ball.mp hz]
  obtain ⟨x,hx,d⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' (zero_lt_one.trans j) j _ hc)
  have h : x ∈ closedBall b 13 := by
    rw [mem_closedBall]
    linarith [dist_triangle x z b,dist_comm z x]
  have c : Continuous (Dilation.back Λ) := by unfold Dilation.back; fun_prop
  apply clear h
  rcases hx with i|o
  · exact Or.inl (component_frontier v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed
      _ (c.frontier_preimage_subset _ i))
  exact Or.inr (component_frontier v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed
    _ (c.frontier_preimage_subset _ o))

theorem Near.ball (n : Near (collar v Λ) ε w w')
    (clear : closedBall b 13 ⊆ Dilation.back Λ ⁻¹' away v) :
    ⇑w' =ᵐ[ν.restrict (Metric.ball b 12 ×ˢ univ)] ⇑w :=
  n.unchanged measurableSet_ball (disjoint_collar clear)

theorem Profile.collar_ne {α : Kernel.Preparation} {κ : ℝ}
    {X : Kernel.Zone α κ 1} {Y : Kernel.Zone α κ 0.9}
    (pl : 0 < Λ) (i : (core v.R v.z).Nonempty) (pe : 0 < ε) (d : ε ≤ 1)
    (h : Agrees X Y (core v.R v.z) (core v.S v.w) 1 Λ w) :
    (localized (collar_meas v Λ) pe.le).modulate d w ≠ w :=
  localized_ne (collar_meas v Λ) pe d h (collar_pos pl i)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
