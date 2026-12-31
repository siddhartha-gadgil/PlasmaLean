/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Phase
public import PlasmaLean.Design.CircularMovingGraphSolidTurn
public import PlasmaLean.Design.CircularMovingGraphSolidHull

/-! # A parametrized closed Jordan disk for a periodic plane section -/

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

variable {Z : ℝ → Plane}

/-- The boundary parametrization extends to an ambient homeomorphism
and the full closed disk is the filled hull of the trajectory. -/
theorem jordan (c : Continuous Z) (period : Function.Periodic Z (2*π))
    (inj : ∀ x y, Z x = Z y → ∃ n : ℤ, x = y + n • (2*π)) :
    ∃ e : ℂ ≃ₜ Plane, (∀ t, e (Circle.exp t) = Z t) ∧
      e '' sphere 0 1 = range Z ∧ e '' closedBall 0 1 = TauCeti.filledHull (range Z) := by
  let h := Complex.equivRealProdCLM.toHomeomorph
  let f := fun z : Circle => h.symm (Z (Solid.label z))
  have rep (a : ℝ) : f (Circle.exp a) = h.symm (Z a) := by
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (Solid.exp_label (Circle.exp a))
    unfold f
    rw [hm,period.int_mul m a]
  have q : IsQuotientMap (fun t : Solid.Turn => Circle.exp t) :=
    IsQuotientMap.of_surjective_continuous Solid.angle_surjective (by fun_prop)
  have cf : Continuous f := by
    apply q.continuous_iff.mpr
    simp only [Function.comp_def,rep]
    exact h.symm.continuous.comp (c.comp continuous_subtypeVal)
  have jf : Function.Injective f := by
    intro x y
    obtain ⟨a,rfl⟩ := Circle.exp_surjective x
    obtain ⟨b,rfl⟩ := Circle.exp_surjective y
    rw [rep,rep]
    intro eq
    obtain ⟨m,hm⟩ := inj a b (h.symm.injective eq)
    exact Circle.exp_eq_exp.mpr ⟨m,by simpa [zsmul_eq_mul] using hm⟩
  let g := Equiv.ofInjective f jf
  let φ : sphere (0:ℂ) 1 ≃ₜ range f :=
    Continuous.homeoOfEquivCompactToT2 (f := g) (cf.subtype_mk fun t => mem_range_self t)
  obtain ⟨a,ha,_⟩ := φ.exists_homeomorph_sphere_eq
  let e := a.trans h
  have rim (t : ℝ) : e (Circle.exp t) = Z t := by
    change h (a (Circle.exp t)) = _
    rw [(ha (Circle.exp t)).trans (rep t),h.apply_symm_apply]
  have bd : e '' sphere 0 1 = range Z := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨b,hb⟩ := Circle.exp_surjective (⟨z,hz⟩ : Circle)
      exact ⟨b,(rim b).symm.trans (congrArg (fun u : Circle => e u) hb)⟩
    rintro _ ⟨b,rfl⟩
    exact ⟨Circle.exp b,(Circle.exp b).property,rim b⟩
  have proper (S : Set ℂ) : Bornology.IsBounded (e '' S) ↔ Bornology.IsBounded S := by
    constructor
    · intro k
      apply (k.isCompact_closure.image e.symm.continuous).isBounded.subset
      intro x hx
      exact ⟨e x,subset_closure (mem_image_of_mem _ hx),e.symm_apply_apply x⟩
    exact fun k => (k.isCompact_closure.image e.continuous).isBounded.subset (image_mono subset_closure)
  refine ⟨e,rim,bd,?_⟩
  rw [← bd,← e.image_filledHull proper,TauCeti.filledHull_sphere _ zero_le_one]

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
