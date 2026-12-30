/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticCollar

/-! # The two magnetic surfaces admit smooth test data before dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Forms Contract Design.RationalStellarator PolynomialField Vacuum
open Fields.QSRank
open scoped Classical

namespace Resolved.Orbit
open InnerProductSpace

variable {K : Plane → Space} {R Z : ℝ → ℝ → ℝ} {U : Set Space}
  {ι : ℝ} {B : Space → Space}
namespace Magnetic

open Mild.Pulse.Spatial

theorem smooth_mark {τ β ε : ℝ} {v : Device τ β} {u : InteriorSeed v.poly}
    (p : 0 < ε) (e : u.RealizedTorus (v.v.field v.H) R Z)
    (s : range (Forms.torusMap R Z) ⊆ core v.v.R v.v.z) :
    ∃ k : Collar (supportField v ε), Smooth k ∧ Identifies k v ε ∧
      Follows k (core v.v.R v.v.z) (range (Forms.torusMap R Z)) := by
  have t := field_rescale (S:=R) (w:=Z) (x:=u.ι) (B:=v.v.field v.H) (L:=1) (by simpa using e.field) one_pos
    (magnetic_positive p)
  have c : ContDiffOn ℝ ∞ (supportField v ε) (core v.v.R v.v.z) :=
    contDiffOn_const.smul (fun x i => ((vacuum_analytic v.vac) x i).contDiffAt.contDiffWithinAt)
  obtain ⟨k,t,r⟩ := smooth_collar e.emb e.analytic e.irr t v.vac.isOpen c s
  exact ⟨k,t,fun _ _ => rfl,r⟩

theorem smooth_pair {τ β ε : ℝ} (v : Device τ β) (p : 0 < ε) :
    ∃ k l : Collar (supportField v ε),
      Smooth k ∧ Smooth l ∧ Identifies k v ε ∧ Identifies l v ε ∧
      Follows k (core v.v.R v.v.z) (range (Forms.torusMap v.pair.R v.pair.z)) ∧
      Follows l (core v.v.R v.v.z) (range (Forms.torusMap v.pair.S v.pair.w)) := by
  obtain ⟨k,d,i,a⟩ := smooth_mark p v.pair.one v.pair.first
  obtain ⟨l,c,j,b⟩ := smooth_mark p v.pair.two v.pair.second
  exact ⟨k,l,d,c,i,j,a,b⟩


end Magnetic

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
