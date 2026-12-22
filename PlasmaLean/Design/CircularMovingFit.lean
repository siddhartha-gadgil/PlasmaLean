/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTwistStrip

/-! # One set of parameters for all sufficiently small comparison radii -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped Interval

namespace MetricSheet

open Setup

variable {t m M β N μ r C D A B J Q x y L δ E : ℝ} {q : Plan} {S T : MetricSheet t m M β}

structure Fits (d : Settings) (s r C L F m D : ℝ) : Prop where
  room : d.s+2*d.r ≤ s
  small : 4*d.r ≤ 1
  rad : 4*d.r ≤ r
  cap : 2 ≤ d.L
  top : C + 81*(C*L*D) ≤ d.M
  energy : pencilCap C L F + 2 ≤ d.B
  velocity : pencilCap C L F + 1 + 2*F ≤ d.B
  lower : d.m + C*(4*d.r) + 81*(C*L*D) ≤ m/2

theorem fit_settings {γ s R : ℝ} (pg : 0 < γ) (lg : γ ≤ 1)
    (ps : 0 < s) (pr : 0 < r) (pc : 0 < C) (pm : 0 < m) (pR : 0 < R) (L F : ℝ) :
    ∃ (d : Settings) (ε : ℝ), d.γ = γ ∧ d.ρ = 4 ∧ d.r ≤ R ∧ 0 < ε ∧
      ∀ D ∈ Ioo (0:ℝ) ε, Fits d s r C L F m D := by
  let a := min R (min (s/4) (min (1/4) (min (r/4) (m/32/C))))
  have pa : 0 < a := by unfold a; positivity
  have split : a ≤ R ∧ a ≤ s/4 ∧ a ≤ 1/4 ∧ a ≤ r/4 ∧ a ≤ m/32/C := by
    simp only [← le_min_iff]
    exact le_rfl
  obtain ⟨le,u,v,w,k⟩ := split
  let P := pencilCap C L F
  let d : Settings := ⟨s/2,4,2,max 0 (max (P+2) (P+1+2*F)),m/4,C+1,γ,a,
    by positivity,by norm_num,by norm_num,le_max_left _ _,by positivity,by positivity,
    pg,lg,pa,by linarith⟩
  have tend : Continuous (fun D : ℝ => 81*(C*L*D)) := by fun_prop
  obtain ⟨ε,pe,small⟩ := Metric.eventually_nhds_iff.mp
    (tend.continuousAt.eventually (gt_mem_nhds
      (show 81*(C*L*0) < min 1 (m/8) by simp [pm])))
  refine ⟨d,ε,rfl,rfl,le,pe,?_⟩
  intro D hd
  have sm : 81*(C*L*D) < min 1 (m/8) :=
    small (y := D) (by rw [Real.dist_eq,sub_zero,abs_of_pos hd.1]; exact hd.2)
  obtain ⟨l,h⟩ := lt_min_iff.mp sm
  refine ⟨?_,?_,?_,le_rfl,?_,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),?_⟩
  all_goals dsimp [d]; linarith [(le_div_iff₀ pc).mp k]

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
