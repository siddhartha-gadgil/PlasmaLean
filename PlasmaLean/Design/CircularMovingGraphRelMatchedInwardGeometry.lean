/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceEstimates
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayNeighbourhood

/-! # Uniform inward balls and transverse directions on a fixed collar -/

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


def center (d : Space → ℝ) (h : ℝ) (a : Space) := a + h • gradient d a

structure Geometry (b : Surface O) (d : Space → ℝ) (W : Set Space) (h K : ℝ) : Prop where
  level : Level b d
  pos : 0 < h
  constant : 0 < K
  depth : ∀ x y, ‖d x-d y‖ ≤ K*‖x-y‖
  inward : ∀ a ∈ frontier O, ball (center d h a) h ⊆ O
  outer : cthickening (3*h) (frontier O) ⊆ W
  normal : ∀ a x : Space, ‖x-a‖ ≤ 3*h → ‖gradient d x-gradient d a‖ ≤ 1/8

theorem ball_inward (l : Level b d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Ioc (0:ℝ) ε, ∀ a ∈ frontier O, ball (center d h a) h ⊆ O := by
  obtain ⟨K,p,c⟩ := taylor l.smooth l.compact
  refine ⟨1/(2*K),by positivity,?_⟩
  intro h w a ha
  have e : 2*h*K ≤ 1 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 2*K)).mp w.2]
  rw [l.front] at ha
  obtain ⟨u,rfl⟩ := ha
  have j := b.side u (b.n u) (by rw [real_inner_self_eq_norm_sq,b.unit,one_pow]; norm_num)
  have n (y : Space) (hy : y ∈ frontier O) : |⟪b.n u,y-b.F u⟫| ≤ K * ‖y-b.F u‖^2 := by
    rw [l.front] at hy
    obtain ⟨z,rfl⟩ := hy
    rw [← l.normal]
    exact c _ _ (l.vanishing _) (l.vanishing _)
  rw [center,l.normal]
  exact (paired_balls b.regular.op w.1 e (b.unit _) n j.1 j.2).1

theorem geometry (l : Level b d) (o : IsOpen W) (m : frontier O ⊆ W) :
    ∃ h K, Geometry b d W h K := by
  have c : IsCompact (frontier O) := isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier,b.regular.bd.closure.subset frontier_subset_closure⟩
  obtain ⟨δ,t,j⟩ := c.exists_cthickening_subset_open o m
  obtain ⟨ε,u,i⟩ := ball_inward l
  obtain ⟨K,p,g⟩ := bounded_slope (l.smooth.of_le (by norm_num)) l.compact
  obtain ⟨L,q,f⟩ := bounded_slope (l.smooth.fderiv_right (by norm_num)) (l.compact.fderiv ℝ)
  let h := min ε (min (δ/3) (1/(24*L)))
  have e : 0 < h := by unfold h; positivity
  have a : h ≤ δ/3 := (min_le_right _ _).trans (min_le_left _ _)
  have w : h ≤ 1/(24*L) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h,K,l,e,p,fun x y => g y x,i h ⟨e,min_le_left _ _⟩,
    (cthickening_mono (by linarith : 3*h ≤ δ) _).trans j,?_⟩
  intro y x r
  rw [gradient,gradient,← map_sub,LinearIsometryEquiv.norm_map]
  refine (f y x).trans ((mul_le_mul_of_nonneg_left r q.le).trans ?_)
  linarith [(le_div_iff₀ (by positivity : 0 < 24*L)).mp w]

end Mollifier.Inward

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
