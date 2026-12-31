/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Lift
public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Density

/-! # The twist annulus in the coordinates of the small-scale section lemma -/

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

variable {p : Poly} {F : Flow p (2*π)} {A B τ s : ℝ}
  {e : OpenPartialHomeomorph Plane Plane} {E : Plane → Plane}

/-- Real-analytic action coordinates, with no identification other than
the angular period. The area density is defined on a larger open strip
containing the images of the entire closed annulus. -/
structure Annulus (F : Flow p (2*π)) (e : OpenPartialHomeomorph Plane Plane)
    (τ s : ℝ) (T : Plane → Plane) : Prop where
  period : Function.Periodic (place e s) ((2*π,0) : Plane)
  unique : ∀ {x y : Plane}, x ∈ larger → y ∈ larger → place e s x = place e s y →
    x.2 = y.2 ∧ ∃ k : ℤ, x.1 = y.1 + k • (2*π)
  coordinate : ∀ x ∈ larger,
    AnalyticAt ℝ (place e s) x ∧ (fderiv ℝ (place e s) x).det ≠ 0 ∧
    place e s x ∈ e.source ∧
    normal e (place e s x) = ((s * √x.2 : ℝ) : ℂ) * Complex.exp ((x.1:ℂ)*Complex.I)
  defined : ∀ x ∈ larger, Returns F (place e s x)
  analytic : AnalyticOnNhd ℝ T larger
  deck : ∀ x, T (x + (2*π,0)) = T x + (2*π,0)
  lift : ∀ x ∈ larger, F.returnMap (place e s x) = place e s (T x)
  branch : ∀ x : Plane, x.2 ∈ Icc 1 5 → |(T x).1 - x.1 - 2*π*omega| ≤ 6 * |τ| * s^2
  image : ∀ x : Plane, x.2 ∈ Icc 1 5 → T x ∈ larger
  flux :
    let ρ := density p (place e s)
    AnalyticOnNhd ℝ ρ larger ∧ (∀ x ∈ larger, 0 < ρ x) ∧
      Function.Periodic ρ ((2*π,0) : Plane) ∧
      ∀ x : Plane, x.2 ∈ Icc 1 5 → ρ (T x) * (fderiv ℝ T x).det = ρ x
  twist : ∃ c > (0:ℝ), ∀ x I, I ∈ Icc (1:ℝ) 5 →
    c ≤ Real.sign τ * deriv (fun t => (T (x,t)).1) I

theorem Wide.annulus {r : ℝ} (w : Wide F A B τ (s/B) e E)
    (a : 0 < A) (b : 0 < B) (ab : A*B = 2) (hb : (3-5/2)*A/omega=B)
    (h : CircleInput τ (s/B) r E) :
    Annulus F e (τ/B^2) s (twistStep τ (s/B) E) := by
  have v := h.2.1
  have c := place_eq e hb b s
  refine ⟨?_,?_,?_,?_,w.analytic a b v,w.deck,?_,?_,w.image,?_,?_⟩
  · intro x
    rw [show x+((2*π,0):Plane)=(x.1+2*π,x.2) by ext <;> simp,place,place]
    exact congrArg (fun y : Plane => e.symm (s • y)) (polar_period _ _ _)
  · rw [c]
    exact fun j k q => w.unique a b ab v j k q
  · intro x hx
    have y := Ioo_subset_Icc_self hx.2
    have t := (w.rep x y).1
    rw [SectionAudit.change hb b] at t
    refine ⟨?_,?_,e.map_target t,scaled _ _ t⟩
    · rw [c]; exact w.coord_analytic y
    rw [c]; exact w.coord_det a b v y
  · rw [c]
    exact fun x hx => launch (w.regular x (Ioo_subset_Icc_self hx.2))
  · rw [c]; exact w.lift
  · intro x hx
    rw [abs_div,abs_of_nonneg (sq_nonneg B),
      show 6 * (|τ| / B^2) * s^2 = 6 * |τ| * (s/B)^2 by rw [div_pow]; ring]
    exact w.branch x hx
  · rw [c]
    exact w.density a b v
  have sign : Real.sign (τ/B^2) = Real.sign τ := by
    rcases lt_or_gt_of_ne h.1 with k|k
    · rw [Real.sign_of_neg k,Real.sign_of_neg (div_neg_of_neg_of_pos k (by positivity))]
    rw [Real.sign_of_pos k,Real.sign_of_pos (div_pos k (by positivity))]
  rw [sign]
  exact h.signed_twist

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
