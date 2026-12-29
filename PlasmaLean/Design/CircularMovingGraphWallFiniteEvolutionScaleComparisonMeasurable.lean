/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonCrossing

/-! # Measurability across both moving traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

namespace Bulk

variable {Φ : Space ≃ₜ Space}

theorem measured_piece {f : Space → Values} (m : MeasurableSet D) (c : ContinuousOn f D) :
    Measurable (D.indicator f) := by
  classical
  have j : D.indicator f = D.piecewise f 0 := by
    funext x
    by_cases h : x ∈ D <;> simp [h,Set.piecewise]
  rw [j]
  exact c.measurable_piecewise continuous_zero.continuousOn m

theorem measured_initial (w : Device τ b) :
    Measurable ((Plasma w).indicator (equilibrium w)) := by
  have i := inner_side w.v
  have o := middle_side w.wall
  have b : Inner w ⊆ Plasma w := w.v.dom.nested
  have s : Plasma w = Inner w ∪ (Plasma w \ Inner w) := by
    symm
    exact union_sdiff_cancel b
  rw [s,indicator_union_of_disjoint disjoint_sdiff_right]
  apply Measurable.add
  · apply measured_piece i.md
    exact ((i.cont.mono subset_closure).prodMk (continuousOn_const (c:=(512696.52288:ℝ)))).congr
      (fun _ m => equilibrium_one m)
  apply measured_piece o.md
  exact ((o.cont.mono subset_closure).prodMk (continuousOn_const (c:=(461426.870592:ℝ)))).congr
    (fun _ m => equilibrium_two m)

theorem measured_variation (w : Device τ b) (h : ContDiff ℝ 1 Φ)
    (d : EqOn Φ id (Plasma w)ᶜ) : Measurable (variation w Φ) := by
  let u := ((Plasma w).indicator (equilibrium w)) ∘ Φ.symm
  let A := fderiv ℝ Φ ∘ Φ.symm
  let j := fun y => (A y).det
  let Y : Space → Values := fun y => (|j y|⁻¹ • A y (u y).1,
    (u y).2 * (j y)⁻¹ ^ ((4:ℝ)/3))
  have mu : Measurable u := (measured_initial w).comp Φ.symm.continuous.measurable
  have ca : Continuous A := (h.continuous_fderiv one_ne_zero).comp Φ.symm.continuous
  have mj : Measurable j := (ContinuousLinearMap.continuous_det.comp ca).measurable
  have ma : Measurable (fun y => A y (u y).1) :=
    (show Continuous (fun p : (Space →L[ℝ] Space) × Space => p.1 p.2) from
      continuous_fst.clm_apply continuous_snd).measurable.comp
        (ca.measurable.prodMk mu.fst)
  have my : Measurable Y :=
    ((continuous_abs.measurable.comp mj).inv.smul ma).prodMk (mu.snd.mul (mj.inv.pow measurable_const))
  have r : variation w Φ = (Plasma w).indicator Y - (Plasma w).indicator (equilibrium w) := by
    funext y
    by_cases a : y ∈ Plasma w
    · simp only [variation,Pi.sub_apply,indicator_of_mem a,Y,j,A,u,Function.comp_apply,
        indicator_of_mem (source_mem d a),equilibrium,transported,pushField,density]
    simp only [variation,Pi.sub_apply,indicator_of_notMem a,sub_zero]
  rw [r]
  exact (my.indicator w.v.dom.oo.measurableSet).sub (measured_initial w)

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
