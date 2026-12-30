/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableLaw

/-! # The two pressure levels control actual distance to their interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
namespace Interface
open InnerProductSpace
variable {O V : Set Space} {b : Dilute.FirstFlux.Surface O}
    {d : Space → ℝ} {x y n : Space} {R K δ : ℝ}

theorem normal_distance (p : 0 < R) (u : ‖n‖ = 1)
    (r : infDist x O = dist x y) (c : ball (y+R • n) R ⊆ O) :
    ‖x-y‖ ≤ |⟪n,x-y⟫| := by
  rcases (infDist_nonneg (x:=x) (s:=O)).eq_or_lt with q|q
  · rw [← dist_eq_norm,← r,← q]
    exact abs_nonneg _
  have a := (disjoint_ball_ball_iff q p).mp (disjoint_ball_infDist.mono_right c)
  have b := pow_le_pow_left₀ (add_pos q p).le a 2
  rw [r,dist_eq_norm,dist_eq_norm,← sub_sub,norm_sub_sq_real,real_inner_smul_right,
    real_inner_comm n,norm_smul,Real.norm_eq_abs,abs_of_pos p,u,mul_one] at b
  have m : R*‖x-y‖ ≤ R*(-⟪n,x-y⟫) := by linarith only [b]
  exact (le_of_mul_le_mul_left m p).trans (neg_le_abs _)

theorem paired (g : Level b d) :
    ∃ R > (0:ℝ), ∀ y ∈ frontier O,
      ‖gradient d y‖ = 1 ∧ ball (y+R • gradient d y) R ⊆ O ∧
      ball (y+R • (-gradient d y)) R ⊆ Oᶜ := by
  obtain ⟨K,p,a⟩ := taylor g.smooth g.compact
  let R := (2*K)⁻¹
  have r : 0 < R := by unfold R; positivity
  have m : 2*R*K ≤ 1 := by unfold R; field_simp; exact le_rfl
  refine ⟨R,r,?_⟩
  intro x hx
  rw [g.front] at hx
  obtain ⟨q,rfl⟩ := hx
  have s := b.side q (b.n q) (by rw [real_inner_self_eq_norm_sq,b.unit,one_pow]; norm_num)
  have t (y : Space) (hy : y ∈ frontier O) : |⟪b.n q,y-b.F q⟫| ≤ K * ‖y-b.F q‖^2 := by
    rw [g.front] at hy
    obtain ⟨v,rfl⟩ := hy
    rw [← g.normal]
    exact a _ _ (g.vanishing _) (g.vanishing _)
  rw [g.normal]
  exact ⟨b.unit _,paired_balls b.regular.op r m (b.unit _) t s.1 s.2⟩

theorem nearest (g : Level b d) (x : Space) :
    ∃ y ∈ frontier O, (∀ z ∈ frontier O, dist x y ≤ dist x z) ∧
      ‖x-y‖ ≤ |⟪gradient d y,x-y⟫| := by
  obtain ⟨R,p,f⟩ := paired g
  obtain ⟨_,l⟩ := g.rolling
  by_cases a : x ∈ O
  · obtain ⟨y,h,j⟩ := exists_mem_frontier_infDist_compl_eq_dist a l.proper
    obtain ⟨q,_,c⟩ := f _ h
    have e := normal_distance p ((norm_neg _).trans q) j c
    rw [inner_neg_left,abs_neg] at e
    refine ⟨y,h,?_,e⟩
    intro z hz
    rw [← j,← infDist_closure]
    exact infDist_le_dist_of_mem (frontier_subset_closure (by rwa [frontier_compl]))
  obtain ⟨y,h,j⟩ := Mollifier.front l a
  obtain ⟨q,c,_⟩ := f _ h
  refine ⟨y,h,?_,normal_distance p q j c⟩
  intro z hz
  rw [← j,← infDist_closure]
  exact infDist_le_dist_of_mem (frontier_subset_closure hz)

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
