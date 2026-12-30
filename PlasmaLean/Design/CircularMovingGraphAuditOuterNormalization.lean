/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterIdentity

/-! # A uniform straight-label inverse for every admissible central launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy
open Newton.OuterAudit

/-- The central winding can be presented with a bounded inverse label,
without changing the physical field, for every slope in the retained
neighborhood. This also applies when its original labels arose from a
different holomorphic iteration. -/
theorem regular_labels {K B : Map3} {ι η : ℝ} (seed : ImmersedSeed K B ι)
    (pg : 0 < η) (lg : η ≤ 1) (ret : ι ∈ retained (2*η) 1) :
    ∃ s r δ : ℝ, 0 < s ∧ 0 < r ∧ 0 < δ ∧
      ∀ t ∈ Ioo (0:ℝ) δ, ∀ x ∈ retained η 3, |x-ι| < δ →
      ∀ {r' b : ℝ}, 0 < r' → ∀ a : WindingTrace K B t x r' b,
        ∃ y : WindingTrace K B t x r b, y.X = a.X ∧ InverseControl y.A s := by
  obtain ⟨a,_⟩ := seed.scaled_surface
  obtain ⟨r,pr,s,L,C,d,e,R,ps,pc,pd,pe,F,⟨family⟩,good⟩ := a.scaled_family pg lg ret
  obtain ⟨u,pu,ok⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp good)
  let z := min 1 ((1/2)/C)
  have pz : 0 < z := by unfold z; positivity
  let δ := min 1 (min R (min u (min (z*e/2) (z*d))))
  have pδ : 0 < δ := lt_min one_pos (lt_min family.radius (lt_min pu
    (lt_min (by positivity) (by positivity))))
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := (show δ ≤ 1 ∧ δ ≤ R ∧ δ ≤ u ∧ δ ≤ z*e/2 ∧ δ ≤ z*d by
    simp only [← le_min_iff]; exact le_rfl)
  refine ⟨s/2,r,δ,half_pos ps,pr,pδ,?_⟩
  intro t ht x hx close r' b pos tr
  have ct : dist t 0 < u := by
    rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_le a₃
  have px : x ∈ patch ι (2*η) R := by
    rw [patch,mul_div_cancel_left₀ η two_ne_zero]
    refine ⟨hx,?_⟩
    rw [abs_lt] at close
    exact ⟨by linarith,by linarith⟩
  obtain ⟨G,w,af,aa,c⟩ := ok ct ht.1 x px (close.le.trans a₁)
    z pz (min_le_left _ _) (close.le.trans a₄) (by rw [abs_of_pos ht.1]; exact ht.2.trans_le a₅)
  let m : MarkedSeed K B ι 0 := ⟨seed.ak,seed.imm,seed.kx,seed.ku,seed.F,seed.c,
    seed.af,fun i j => by simp [seed.fx],seed.fu,seed.vel,seed.pot⟩
  obtain ⟨Y,_,YA⟩ := AffineSurface.realizeWithLabels m w af aa
  have v : InverseControl Y.A (s/2) := by
    rw [YA]
    exact c.inverse_control ps ((le_div_iff₀ pc).mp (min_le_right _ _))
  exact same_trace seed.imm a.reg ⟨ht.1.le,ht.2.le.trans a₁⟩ tr pos pr Y v

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
