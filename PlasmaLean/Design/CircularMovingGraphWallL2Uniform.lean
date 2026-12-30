/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Pull
public import PlasmaLean.Design.CircularMovingGraphAuditStable

/-! # Uniform C¹ estimates for compositions on a compact set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal


variable {S : Type} [TopologicalSpace S] {T : Type} [NormedAddCommGroup T]
    {δ ε : ℝ}

theorem compact_near {A : Set S} (h : IsCompact A) {p : S → T → Prop}
    (op : ∀ q ∈ A, ∀ᶠ z : S × T in 𝓝 (q,0), p z.1 z.2) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q ∈ A, ∀ e : T, ‖e‖ < ε → p q e := by
  let P := {z : S × T | p z.1 z.2}
  have sub : A ×ˢ {0} ⊆ interior P := by
    rintro ⟨q,x⟩ ⟨hq,hx : x = 0⟩
    subst x
    exact mem_interior_iff_mem_nhds.mpr (op q hq)
  obtain ⟨U,V,_,oV,sU,sV,inc⟩ := generalized_tube_lemma h isCompact_singleton
    isOpen_interior sub
  obtain ⟨a,pa,ball⟩ := _root_.Metric.mem_nhds_iff.mp (oV.mem_nhds (sV rfl))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pa)] with e he q hq x hx
  exact interior_subset (inc (show (q,x) ∈ U ×ˢ V from
    ⟨sU hq,ball (by rw [_root_.Metric.mem_ball,dist_zero_right]; exact hx.trans he)⟩))

variable [NormedSpace ℝ T]

def Small (ε : ℝ) (η : Plane → T) : Prop :=
  ∀ q ∈ angularCell, ‖η q‖ < ε ∧ ‖fderiv ℝ η q‖ < ε

theorem Small.mono {η : Plane → T} (h : Small δ η) (le : δ ≤ ε) : Small ε η :=
  fun q hq => ⟨(h q hq).1.trans_le le,(h q hq).2.trans_le le⟩

theorem Small.pair {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {η : Plane → T} {ξ : Plane → R} (h : Small ε η) (k : Small ε ξ)
    (c : ContDiff ℝ 1 η) (d : ContDiff ℝ 1 ξ) :
    Small ε (fun q => (η q,ξ q)) := by
  intro q hq
  have e := (((c.differentiable one_ne_zero q).hasFDerivAt).prodMk
    (d.differentiable one_ne_zero q).hasFDerivAt).fderiv
  rw [e,ContinuousLinearMap.opNorm_prod,Prod.norm_def,Prod.norm_def]
  exact ⟨max_lt (h q hq).1 (k q hq).1,max_lt (h q hq).2 (k q hq).2⟩

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
