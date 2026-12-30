/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInwardLoad

/-! # The geometric hypotheses for the relative symmetric stress construction -/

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
open Ray (times time_pos)
variable {D : Space → ℝ}


theorem ray_bounds {f : Space → Space} (g : Geometry b d W h K) (ma : a ∈ frontier O)
    (mv : v ∈ pad d h a) (z : Space) (m : 0 < M) (p : r ∈ Ioc (0:ℝ) (h/4))
    (e : Residual.Estimates b r M f) (l : tsupport f ⊆ ball a (h/8)) :
    (∫ t in times, ‖f (Ray.base t z v)‖) ≤ cost M K h * r * fraction r O z ∧
      (∫ t in times, ‖fderiv ℝ f (Ray.base t z v)‖) ≤ cost M K h := by
  by_cases j : (visits f z v).Nonempty
  · obtain ⟨q,u⟩ := (compact_visits f z v).exists_isLeast j
    obtain ⟨s,w⟩ := (compact_visits f z v).exists_isGreatest j
    have i : Icc q s ⊆ times := Icc_subset_Icc u.1.1.1 w.1.1.2
    have t : visits f z v ⊆ Icc q s := fun _ k => ⟨u.2 k,w.2 k⟩
    have a₀ : s ∈ Icc q 1 := ⟨u.2 w.1,w.1.1.2⟩
    rw [shorten_value i t,shorten_derivative i t]
    exact ⟨value_bound g ma mv m p e l u.1.1 u.1.2 a₀ w.1.2,
      derivative_bound g ma mv m p e l u.1.1 u.1.2 a₀ w.1.2⟩
  have t := (not_nonempty_iff_eq_empty.mp j).subset
  rw [shorten_value (empty_subset _) t,shorten_derivative (empty_subset _) t,
    setIntegral_empty,setIntegral_empty]
  have k := (cost_pos m g.constant g.pos).le
  exact ⟨mul_nonneg (mul_nonneg k p.1.le) (range p.1 O z).1,k⟩

theorem Geometry.collar (g : Geometry b d W h K) : Ray.Collar b W (common O d h) := by
  have t : 0 < h/4 := by linarith [g.pos]
  refine ⟨common_open O d h,g.connected,g.subset,⟨h/4,t,fun _ j _ => g.filled j⟩,?_⟩
  intro a ma
  obtain ⟨ψ,j,l,j₀,x⟩ := g.anchor ma
  refine ⟨ball a (h/8),ψ,isOpen_ball,mem_ball_self (by linarith [g.pos]),j,j₀,x,?_⟩
  intro M m
  refine ⟨h/4,cost M K h,t,cost_pos m g.constant g.pos,?_⟩
  intro r p f e y
  exact ⟨fun _ mv _ my _ i => g.full ma (l mv) (y my) i p,
    fun _ mv z => (ray_bounds g ma (l mv) z m p e y).1,
    fun _ mv z => (ray_bounds g ma (l mv) z m p e y).2⟩

theorem Geometry.clear (g : Geometry b d W h K) :
    thickening (h/2) (common O d h) ⊆ O ∩ W := by
  intro x mx
  obtain ⟨y,i,j⟩ := mem_thickening_iff.mp mx
  simp only [common,mem_iUnion] at i
  obtain ⟨a,m,n⟩ := i
  have t : x ∈ ball (center d h a) h := by
    apply mem_ball.mpr
    linarith only [j,mem_ball.mp n,g.pos,dist_triangle x y (center d h a)]
  refine ⟨g.inward _ m t,g.patch m (mem_ball.mpr ?_)⟩
  have u : dist (center d h a) a = h := by rw [dist_eq_norm,g.axis m]
  linarith only [u,mem_ball.mp t,dist_triangle x (center d h a) a]

/-- The full-volume fraction domain is selected before the size of the
load and the smoothing radius. It is connected and on the gas side of
the pressure contact. -/
theorem collar (l : Level b d) (o : IsOpen W) (m : frontier O ⊆ W) :
    ∃ U, Ray.Collar b W U := by
  obtain ⟨_,_,g⟩ := geometry l o m
  exact ⟨_,g.collar⟩

end Mollifier.Inward

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
