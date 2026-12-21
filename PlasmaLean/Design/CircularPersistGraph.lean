/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistSection

/-! # A compact lift of the invariant section in the open twist strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem lifted_graph (d : SectionWitness F R z ι) :
    ∃ (τ s r : ℝ) (E : Plane → Plane) (g : InvariantGraph τ s r E),
      (∀ t, (g.X t).2 ∈ Ioo d.chart.lo d.chart.hi) ∧
      (∀ t, d.chart.R (g.X t) = g.X (t+d.Ω)) ∧
      Function.Periodic (d.chart.C ∘ g.X) (2*π) ∧ range (d.chart.C ∘ g.X) = range d.Z := by
  obtain ⟨A,B,τ,s,r,l,ha,hb,ht,hs,_,hf,om,lo,hi,step,coord⟩ := d.polar
  have input : CircleInput τ s r l.E :=
    ⟨ht,hs,hf,l.sm,l.meets,l.error_analytic ha hb ht hs,l.finite r hf⟩
  obtain ⟨g⟩ := input.graph
  have ins (t : ℝ) : (g.X t).2 ∈ Ioo d.chart.lo d.chart.hi := by
    rw [lo,hi]
    exact g.interior hf t
  have eq (t : ℝ) : d.chart.R (g.X t) = g.X (t+d.Ω) := by
    rw [step,om]
    exact g.equation t
  let Y := d.chart.C ∘ g.X
  have cy : Continuous Y := by
    unfold Y
    rw [coord]
    exact continuous_iff_continuousAt.mpr fun t =>
      (l.coord_analytic (x := g.X t) (Ioo_subset_Icc_self (g.interior hf t))).continuousAt.comp
        g.smooth.continuous.continuousAt
  have py : Function.Periodic Y (2*π) := by
    intro t
    simp only [Y,Function.comp_apply,InvariantGraph.X,g.degree,g.periodic t,coord]
    exact congrArg (fun v : Plane => l.e.symm (s • v)) (polar_period A B (g.X t))
  have iy (t) : F.returnMap (Y t) = Y (t+d.Ω) :=
    (d.chart.action _ _ (Ioo_subset_Icc_self (ins t))).trans (congrArg d.chart.C (eq t))
  have ret (t) : F.returnMap (d.Z t) = d.Z (t+d.Ω) := by
    simpa only [mul_div_cancel₀ _ two_pi_pos.ne'] using d.turn.rot t
  obtain ⟨a,b,e,e'⟩ := phase_coincides d.lift.cx g.H.continuous
    (positive_lift g.bounds.1.1 g.bounds.2.1) d.lift.degree g.degree d.Ω
  have hit : d.Z a = Y b := by
    rw [← d.lift.step ret,e] at e'
    have e'' : (d.chart.R (g.H b,d.lift.I a)).1 = (d.chart.R (g.X b)).1 := by
      rw [eq]
      exact e'
    rw [d.lift.chart,e,d.chart.separate _ (d.lift.inside a) (Ioo_subset_Icc_self (ins b)) e'']
    rfl
  have same := orbit_equal d.irr d.turn.cont cy d.per py ret iy hit
  refine ⟨τ,s,r,l.E,g,ins,eq,py,?_⟩
  change range Y = range d.Z
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨a+(x-b),by simpa using same (x-b)⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨b+(x-a),by simpa using (same (x-a)).symm⟩

theorem compact_graph (d : SectionWitness F R z ι) :
    ∃ K : Set Plane, IsCompact K ∧ d.chart.C '' K = range d.Z ∧
      ∀ q ∈ K, q.2 ∈ Ioo d.chart.lo d.chart.hi ∧
        (d.chart.R q).2 ∈ Ioo d.chart.lo d.chart.hi := by
  obtain ⟨τ,s,r,E,g,ins,eq,py,im⟩ := lifted_graph d
  refine ⟨g.X '' Icc 0 (0+2*π),isCompact_Icc.image g.smooth.continuous,?_,?_⟩
  · rw [Set.image_image]
    exact (py.image_Icc two_pi_pos 0).trans im
  · rintro _ ⟨t,_,rfl⟩
    rw [eq]
    exact ⟨ins t,ins _⟩

end PlasmaLean.Circular.Construction.Flow.Persist
