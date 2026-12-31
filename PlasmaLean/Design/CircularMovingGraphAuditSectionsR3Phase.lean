/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothCircle
public import PlasmaLean.Design.CircularShearTwist
public import PlasmaLean.Design.CircularLiftDensity
public import PlasmaLean.Design.CircularRigidLift
public import PlasmaLean.Design.CircularIrrationalShift

/-! # An analytic representative with quantitative derivative and action bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace SectionAudit
open Metric

/-- Agreement at one point fixes the phase. Only the difference of the
two lifted curves is periodic. -/
private theorem translate {T : Plane → Plane} {Y Z : ℝ → Plane} {Ω : ℝ}
    (cy : Continuous Y) (cz : Continuous Z)
    (py : ∀ t, Y (t+2*π) = Y t + ((2*π,0) : Plane))
    (pz : ∀ t, Z (t+2*π) = Z t + ((2*π,0) : Plane))
    (iy : ∀ t, T (Y t) = Y (t+Ω)) (iz : ∀ t, T (Z t) = Z (t+Ω))
    (irr : Irrational (Ω/(2*π))) {s t : ℝ} (hit : Y s = Z t) :
    ∀ u, Y (s+u) = Z (t+u) := by
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hd : DenseRange (fun n : ℕ => n • (Ω : AddCircle (2*π))) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr irr)
  let D := fun u => Y (s+u) - Z (t+u)
  have per : Function.Periodic D (2*π) := by
    intro u
    simp only [D,← add_assoc,py,pz,add_sub_add_right_eq_sub]
  have same (n : ℕ) : Y (s+n • Ω) = Z (t+n • Ω) := by
    induction n with
    | zero => simpa using hit
    | succ n ih =>
      rw [succ_nsmul,← add_assoc,← add_assoc,← iy,← iz,ih]
  intro u
  by_contra h
  have cd : Continuous D := (cy.comp (continuous_const.add continuous_id)).sub
    (cz.comp (continuous_const.add continuous_id))
  have op : IsOpen ((fun v : ℝ => (v : AddCircle (2*π))) '' {v | D v ≠ 0}) :=
    QuotientAddGroup.isOpenMap_coe _ (isOpen_ne_fun cd continuous_const)
  obtain ⟨n,v,hv,e⟩ := hd.exists_mem_open op ⟨_,u,sub_ne_zero.mpr h,rfl⟩
  change (v : AddCircle (2*π)) = n • (Ω : AddCircle (2*π)) at e
  rw [← AddCircle.coe_nsmul] at e
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp e)
  apply hv
  rw [← per.sub_zsmul_eq k,hk,sub_sub_cancel]
  exact sub_eq_zero.mpr (same n)

variable {p : Poly} {F : Flow p (2*π)} {A B τ s r : ℝ} {Z : ℝ → Plane}

/-- The analytic circle obtained by complex iteration agrees, after a phase
translation, with the bounded finite-regularity graph. This retains the
positive angular derivative and the strict action margins. -/
theorem analytic_graph (l : SectionLift F A B τ s Z) (a : 0 < A) (b : 0 < B)
    (ht : τ ≠ 0) (hs : s ≠ 0) (hf : GoodFrequency τ s r) (near : NearShift τ s) :
    ∃ g : InvariantGraph τ s r l.E, AnalyticOnNhd ℝ g.X univ := by
  have h : CircleInput τ s r l.E :=
    ⟨ht,hs,hf,l.sm,l.meets,l.error_analytic a b ht hs,l.finite r hf⟩
  obtain ⟨g⟩ := h.graph
  obtain ⟨D⟩ := l.density a b ht hs
  obtain ⟨H,I,an,mono,deg,per,bd,inv⟩ :=
    (RotationSeries.analytic_circle h D).invariant hf l.meets
  let Y := fun t => (H t,I t)
  let Ω := shift τ s r
  have c : Continuous Y := continuous_iff_continuousAt.mpr fun t => (an t trivial).continuousAt
  obtain ⟨x,y,e,q⟩ := phase_coincides g.H.continuous c.fst mono g.degree deg Ω
  change g.H x = H y at e
  change g.H (x+Ω) = H (y+Ω) at q
  have hit : g.X x = Y y := by
    have r₁ := congrArg Prod.fst (g.equation x)
    have r₂ := congrArg Prod.fst (inv y)
    rw [e] at r₁
    exact Prod.ext e ((l.asChart a b ht hs near hf).separate (H y)
      (Ioo_subset_Icc_self (g.interior hf x)) (bd y) (r₁.trans (q.trans r₂.symm)))
  have px (t : ℝ) : g.X (t+2*π) = g.X t + ((2*π,0) : Plane) := by
    simp [InvariantGraph.X,g.degree,g.periodic t]
  have py (t : ℝ) : Y (t+2*π) = Y t + ((2*π,0) : Plane) := by
    simp [Y,deg,per t]
  have same := translate g.smooth.continuous c px py (T:=twistStep τ s l.E) (Ω:=Ω)
    g.equation inv (hf.irrational_shift ht hs) hit
  refine ⟨g,?_⟩
  have eq : g.X = fun t => Y (y+(t-x)) := by
    funext t
    simpa only [show x+(t-x)=t by ring] using same (t-x)
  rw [eq]
  intro t _
  exact (an _ trivial).comp (f:=fun t => y+(t-x))
    (analyticAt_const.add (analyticAt_id.sub analyticAt_const))

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
