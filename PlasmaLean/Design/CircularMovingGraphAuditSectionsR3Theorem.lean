/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Coefficient

/-! # Analytic small-scale sections of a nondegenerate magnetic return -/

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

variable {p : Poly} {F : Flow p (2*π)} {A B τ : ℝ}

/-- Lemma `lem:sections` in the printed normalization. A single analytic
normal coordinate and family of return lifts serve every sufficiently
small positive scale. The closed disk is the image of the closed unit disk
under a plane homeomorphism taking the circle to the stated section. -/
theorem sections (h : F.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (ht : τ ≠ 0) :
    let τ₀ := τ/B^2
    ∃ (e : OpenPartialHomeomorph Plane Plane) (T : ℝ → Plane → Plane),
      0 ∈ e.source ∧ normal e 0 = 0 ∧ AnalyticAt ℝ (normal e) 0 ∧
      HasStrictFDerivAt (normal e) principal 0 ∧ Coefficient T τ₀ ∧
      ∃ s₀ > (0:ℝ), ∃ c > (0:ℝ), c = |τ₀|/(8*π^2) ∧
      ∀ s ∈ Ioo (0:ℝ) s₀, Annulus F e τ₀ s (T s) ∧
        ∃ (X : ℝ → Plane) (ϖ : ℝ),
          AnalyticOnNhd ℝ X univ ∧ (∀ t, (X t).2 ∈ Ioo 1 5) ∧
          (∀ t, X (t+2*π) = X t + (2*π,0)) ∧
          (∀ t, 0 < deriv (fun y => (X y).1) t) ∧
          (∀ t, T s (X t) = X (t+ϖ)) ∧
          |ϖ - 2*π*omega| ≤ 4 * |τ₀| * s^2 ∧
          (∀ j : ℕ, 0 < j → c*s^2/j ≤
            infDist ((j:ℝ)*ϖ/(2*π)) (range (Int.cast : ℤ → ℝ))) ∧
          AnalyticOnNhd ℝ (place e s ∘ X) univ ∧
          (∀ t, F.returnMap (place e s (X t)) = place e s (X (t+ϖ))) ∧
          Disk F (place e s ∘ X) := by
  intro τ₀
  obtain ⟨e,E,q⟩ := uniform h hh hp hA hB ha hb hd ht
  obtain ⟨h₀,a,l⟩ := q.coordinate
  obtain ⟨s₀,p₀,g⟩ := q.curves hA hB (axes_product hA hB ha hb hd) hb ht
  have u : τ₀ ≠ 0 := div_ne_zero ht (pow_ne_zero _ hB.ne')
  refine ⟨e,family τ B E,q.source,h₀,a,l,q.coefficient hB,s₀,p₀,
    |τ₀|/(8*π^2),div_pos (abs_pos.mpr u) (by positivity),rfl,?_⟩
  intro s hs
  obtain ⟨ann,X,ϖ,⟨an,loc,per,sl,act,disk,_⟩,bound,dioph⟩ := g s hs
  have m (t : ℝ) : X t ∈ larger := ⟨trivial,room (Ioo_subset_Icc_self (loc t))⟩
  refine ⟨ann,X,ϖ,an,loc,per,sl,act,bound,
    fun j hj => distance_bound (dioph j hj),?_,?_,disk⟩
  · intro t _
    exact (ann.coordinate _ (m t)).1.comp (an t trivial)
  intro t
  rw [ann.lift _ (m t),act]

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
