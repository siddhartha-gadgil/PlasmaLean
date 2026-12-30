/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInwardPatch
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayCollar

/-! # Connected region of full gas fraction inside any open face collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank InnerProductSpace
open scoped Classical
namespace Mollifier.Inward
variable {O W : Set Space} {b : Surface O} {d : Space → ℝ}
variable {r h K M q t s : ℝ} {a x y z v : Space}
variable (g : Geometry b d W h K)


def common (O : Set Space) (d : Space → ℝ) (h : ℝ) :=
  ⋃ a ∈ frontier O, pad d h a

theorem common_open (O : Set Space) (d : Space → ℝ) (h : ℝ) : IsOpen (common O d h) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

namespace Geometry
include g

theorem connected : IsConnected (common O d h) := by
  have i : IsConnected (frontier O) := g.level.front.symm ▸ isConnected_range b.cf
  have t : 0 < h/8 := div_pos g.pos (by norm_num)
  have j := (convex_ball (0:Space) (h/8)).isConnected (nonempty_ball.mpr t)
  let F (p : Space × Space) := center d h p.1+p.2
  have c : Continuous F := (continuous_fst.add
    ((g.level.normal_continuous.comp continuous_fst).const_smul h)).add continuous_snd
  have k : F '' (frontier O ×ˢ ball 0 (h/8)) = common O d h := by
    ext x
    simp only [common,mem_iUnion]
    constructor
    · rintro ⟨⟨a,y⟩,⟨m,n⟩,rfl⟩
      refine ⟨a,m,?_⟩
      change center d h a+y ∈ ball (center d h a) (h/8)
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
      exact mem_ball_zero_iff.mp n
    rintro ⟨a,m,n⟩
    exact ⟨(a,x-center d h a),⟨m,mem_ball_zero_iff.mpr
      (by rwa [← dist_eq_norm])⟩,add_sub_cancel _ _⟩
  rw [← k]
  exact (i.prod j).image F c.continuousOn

theorem subset : common O d h ⊆ W := by
  intro x hx
  simp only [common,mem_iUnion] at hx
  obtain ⟨a,m,n⟩ := hx
  exact g.patch m (g.near m n)

theorem filled (p : r ∈ Ioc (0:ℝ) (h/4)) (mx : x ∈ common O d h) :
    fraction r O x = 1 := by
  simp only [common,mem_iUnion] at mx
  obtain ⟨a,m,n⟩ := mx
  simpa using g.full m n (mem_ball_self (by linarith [g.pos] : 0 < h/8))
    (show (1:ℝ) ∈ Icc (1/2:ℝ) 1 by norm_num) p

theorem anchor (ma : a ∈ frontier O) :
    ∃ ψ : Space → ℝ, Ray.Anchor ψ ∧ tsupport ψ ⊆ pad d h a ∧
      tsupport ψ ⊆ common O d h ∧ Ray.region (tsupport ψ) (ball a (h/8)) ⊆ W := by
  obtain ⟨ψ,u,j⟩ := Ray.anchor_in (U:=pad d h a) isOpen_ball
    (mem_ball_self (div_pos g.pos (by norm_num)))
  refine ⟨ψ,u,j,fun x m => mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ma,j m⟩⟩,?_⟩
  exact (Ray.region_convex (convex_ball a (2*h)) (fun _ k => g.near ma (j k))
    (ball_subset_ball (by linarith [g.pos]))).trans (g.patch ma)

end Geometry

end Mollifier.Inward

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
