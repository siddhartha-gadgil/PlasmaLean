/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyDistance

/-! # The outermost core labels belong to its physical interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {φ : Space → ℝ} {k T : ℝ} {P : ℝ → Space ≃ₜ Space}


theorem torus_nontrivial {R z : ℝ → ℝ → ℝ} (e : EmbeddedTorus R z) :
    (range (Forms.torusMap R z)).Nontrivial := by
  by_contra h
  have eq : Forms.torusMap R z = Function.const Plane (Forms.torusMap R z 0) := by
    funext x
    exact by_contra fun k => h ⟨_,mem_range_self x,_,mem_range_self 0,k⟩
  have r := e.immersion 0
  rw [eq,fderiv_const] at r
  have k : ((1,0) : Plane) = (0,0) := r rfl
  norm_num at k

include u

theorem radius :
    ∃ x ∈ range (Forms.torusMap v.R v.z), 0 < ‖x‖ ∧
      IsMaxOn (fun y => ‖y‖) (closure (core v.R v.z)) x := by
  obtain ⟨x,hx,m⟩ := v.dom.ci.exists_isMaxOn ⟨_,subset_closure u.pressure.2.1⟩
    continuous_norm.continuousOn
  obtain ⟨y,hy,n⟩ := (torus_nontrivial v.dom.inner).exists_ne 0
  have px : 0 < ‖x‖ := (norm_pos_iff.mpr n).trans_le
    (m (frontier_subset_closure ((Faces.first u).subset hy)))
  have l : x ∉ core v.R v.z := by
    intro h
    let f := innerSL ℝ x
    have j : IsMaxOn f (closure (core v.R v.z)) x := by
      intro z hz
      change ⟪x,z⟫ ≤ ⟪x,x⟫
      rw [real_inner_self_eq_norm_sq]
      have w : ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (m hz) 2
      nlinarith only [w,norm_sub_sq_real x z,sq_nonneg ‖x-z‖]
    have g := j.isLocalMax (mem_of_superset (v.dom.oi.mem_nhds h) subset_closure)
    have w : f = 0 := g.hasFDerivAt_eq_zero f.hasFDerivAt
    exact (real_inner_self_pos.mpr (norm_pos_iff.mp px)).ne'
      (congrArg (fun L : Space →L[ℝ] ℝ => L x) w)
  refine ⟨x,?_,px,m⟩
  rw [Faces.first u,v.dom.oi.frontier_eq]
  exact ⟨hx,l⟩

theorem volume_pos : 0 < volume.real (core v.R v.z) :=
  ENNReal.toReal_pos (v.dom.oi.measure_pos volume ⟨_,u.pressure.2.1⟩).ne'
    ((measure_mono subset_closure).trans_lt v.dom.ci.measure_lt_top).ne

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
