/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistInverse
public import PlasmaLean.Design.CircularShearTwist
public import PlasmaLean.Design.CircularSectionDet

/-! # Uniform signed twist on the remembered section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem signed_chart (d : SectionWitness F R z ι) :
    ∃ σ c : ℝ, |σ| = 1 ∧ 0 < c ∧ ∀ q : Plane, q.2 ∈ Ioo d.chart.lo d.chart.hi →
      AnalyticAt ℝ d.chart.C q ∧ (fderiv ℝ d.chart.C q).det ≠ 0 ∧
      AnalyticAt ℝ d.chart.R q ∧ c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2 := by
  obtain ⟨A,B,τ,s,r,l,ha,hb,ht,hs,_,hf,_,lo,hi,step,coord⟩ := d.polar
  have input : CircleInput τ s r l.E :=
    ⟨ht,hs,hf,l.sm,l.meets,l.error_analytic ha hb ht hs,l.finite r hf⟩
  obtain ⟨c,pc,tw⟩ := input.signed_twist
  refine ⟨Real.sign τ,c/2,?_,half_pos pc,?_⟩
  · rcases lt_or_gt_of_ne ht with hn|hp
    · simp [Real.sign_of_neg hn]
    · simp [Real.sign_of_pos hp]
  intro q hq
  rw [lo,hi] at hq
  have m := Ioo_subset_Icc_self hq
  rw [coord,step]
  refine ⟨l.coord_analytic m,l.coord_det ha hb hs m,?_,(half_lt_self pc).trans_le (tw _ _ m)⟩
  have ae := l.error_analytic ha hb ht hs q ⟨mem_univ _,hq⟩
  unfold twistStep
  exact ((analyticAt_fst.add analyticAt_const).add
    (analyticAt_const.mul ((analyticAt_const.mul analyticAt_snd).add
      (analyticAt_fst.comp ae)))).prod
    (analyticAt_snd.add (analyticAt_const.mul (analyticAt_snd.comp ae)))

end PlasmaLean.Circular.Construction.Flow.Persist
