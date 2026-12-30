/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterSample

/-! # Real curvature constants fixed independently of later retained sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace OuterAudit

open MetricData.RealBounds
open PlasmaLean.Circular.Construction.Flow (SampleWindow)

theorem restrict {K : ℝ → Map3} {G : Space → Space} {W Y : Set ℝ}
    {t β ρ B r N μ L s : ℝ} (h : SampleWindow K G W t β ρ B r N μ L s) (i : Y ⊆ W) :
    SampleWindow K G Y t β ρ B r N μ L s := by
  obtain ⟨S,a,b⟩ := h
  exact ⟨S,fun x hx => a x (i hx),fun x hx y hy => b x (i hx) y (i hy)⟩

theorem constants {R B₀ : ℝ} (pR : 0 < R) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 < B ∧ lower ρ B ≤ upper B (ρ/2) ∧
    ∀ {g : MetricData} {F : Label}, g.RealBounds F R B₀ → g.RealBounds F (2*ρ) (B/2) := by
  let ρ := min R 1 / 2
  let B := 2*max B₀ 1
  have u : 0 < ρ := by unfold ρ; positivity
  have v : ρ ≤ 1 := by unfold ρ; linarith [min_le_right R (1:ℝ)]
  have h : 1 ≤ B := by unfold B; linarith [le_max_right B₀ (1:ℝ)]
  have p : 0 < B := zero_lt_one.trans_le h
  refine ⟨ρ,B,u,p,le_trans (b := 1) ?_ ?_,?_⟩
  · have l := pow_le_one₀ u.le v (n := 2)
    exact div_le_one_of_le₀ (le_trans
      ((mul_le_of_le_one_left (by positivity : 0 ≤ ρ^2/B) v).trans
        (div_le_one_of_le₀ (l.trans h) p.le))
      (one_le_pow₀ (by linarith : 1 ≤ B+2))) (by positivity)
  · unfold upper
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ (by positivity : 0 ≤ ρ/2) (by linarith)).trans
      (one_le_mul_of_one_le_of_one_le h (by linarith))
  intro g F a
  have l : 2*ρ ≤ R := by unfold ρ; linarith [min_le_left R (1:ℝ)]
  have k : B₀ ≤ B/2 := by unfold B; linarith [le_max_left B₀ (1:ℝ)]
  exact ⟨a.ca,a.cb,a.cc,a.ce,a.pos,fun z => (a.top z).trans k,fun z => (a.energy z).trans k,
    fun z => ⟨l.trans (a.determinant z).1,(a.determinant z).2.trans k⟩,
    fun z => (a.momentum z).trans k,
    fun z => (pow_le_pow_left₀ (by positivity) l 2).trans (a.margin z)⟩

end OuterAudit
end PlasmaLean.Circular.CoilControl.Newton
