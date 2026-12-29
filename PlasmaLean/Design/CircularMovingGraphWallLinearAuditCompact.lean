/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
import Mathlib.Analysis.Normed.Operator.Completeness
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditIntrinsic

/-! # Uniformly bounded graph approximants suffice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type} {l : Filter ι} [l.NeBot]

/-- Weak precompactness in a real Hilbert space, with a common subnet for
all tests. The approximants need only obey an eventual bound. -/
theorem bounded_cluster {x : ι → E} {C : ℝ} (b : ∀ᶠ n in l, ‖x n‖ ≤ C) :
    ∃ y : E, ‖y‖ ≤ C ∧ ∃ h : Filter ι, h.NeBot ∧ h ≤ l ∧
      ∀ T : E →L[ℝ] ℝ, Tendsto (T ∘ x) h (𝓝 (T y)) := by
  let d := InnerProductSpace.toDual ℝ E
  let f (n : ι) (v : E) := d (x n) v
  let L := Ultrafilter.of l
  have s : (L : Filter ι) ≤ l := Ultrafilter.of_le l
  have cp := ContinuousLinearMap.isCompact_image_coe_closedBall (0 : E →L[ℝ] ℝ) C
  obtain ⟨_,⟨g,hg,rfl⟩,a⟩ := cp.ultrafilter_le_nhds (L.map f) (by
    change Filter.map f (L : Filter ι) ≤ _
    rw [le_principal_iff,mem_map]
    filter_upwards [s b] with n hn
    exact ⟨d (x n),by simpa [mem_closedBall_iff_norm,d] using hn,rfl⟩)
  obtain ⟨y,rfl⟩ := d.surjective g
  have u : Tendsto f (L : Filter ι) (𝓝 (fun z => d y z)) := a
  refine ⟨y,by simpa [mem_closedBall_iff_norm,d] using hg,L,inferInstance,s,?_⟩
  intro T
  obtain ⟨z,rfl⟩ := d.surjective T
  have t := tendsto_pi_nhds.mp u z
  simpa only [Function.comp_def,f,d,InnerProductSpace.toDual_apply_apply,
    real_inner_comm z] using t

theorem bounded_range {J : E →L[ℝ] F} {x : ι → E} {y : F} {C : ℝ}
    (b : ∀ᶠ n in l, ‖x n‖ ≤ C)
    (t : ∀ z : F, Tendsto (fun n => ⟪z,J (x n)⟫) l (𝓝 ⟪z,y⟫)) :
    ∃ a : E, ‖a‖ ≤ C ∧ J a = y := by
  obtain ⟨a,ba,h,nh,p,s⟩ := bounded_cluster b
  refine ⟨a,ba,?_⟩
  apply ext_inner_left ℝ
  intro z
  exact tendsto_nhds_unique (s ((innerSL ℝ z).comp J)) ((t z).mono_left p)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
