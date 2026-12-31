/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Scale

/-! # Clockwise complex coordinate and printed ellipse normalization -/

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
  {e : OpenPartialHomeomorph Plane Plane} {E : ℝ → Plane → Plane}

/-- The principal coordinate ℓ(r,z) = r/√11 − i z. -/
def principal : Plane →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (((√11 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (-ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The normal coordinate of a physical point of the section. -/
def normal (e : OpenPartialHomeomorph Plane Plane) := principal ∘ e

/-- Scaled normal coordinates mapped to the physical cross-section. -/
def place (e : OpenPartialHomeomorph Plane Plane) (s : ℝ) (x : Plane) :=
  e.symm (s • polarPoint (√11) 1 x)

theorem linear_value (z : Plane) : principal z = ⟨z.1/√11,-z.2⟩ := by
  change Complex.equivRealProdCLM.symm ((√11 : ℝ)⁻¹ * z.1,-z.2) = _
  rw [mul_comm,← div_eq_mul_inv]
  rfl

theorem Chart.coordinate (c : Chart F A B τ e E) :
    normal e 0 = 0 ∧ AnalyticAt ℝ (normal e) 0 ∧
      HasStrictFDerivAt (normal e) principal 0 := by
  refine ⟨by simp [normal,c.origin],(principal.analyticAt (e 0)).comp (f:=e) c.analytic,?_⟩
  exact (principal.hasStrictFDerivAt.comp (0:Plane) c.linear)

theorem ellipse_ratio (hb : (3-5/2)*A/omega=B) : A = √11 * B := by
  rw [omega] at hb
  field_simp at hb
  linarith

theorem change (hb : (3-5/2)*A/omega=B) (b : 0 < B) (x : Plane) (s : ℝ) :
    (s/B) • polarPoint A B x = s • polarPoint (√11) 1 x := by
  rw [ellipse_ratio hb]
  ext <;> simp [polarPoint,ellipse,ellipseX,ellipseY] <;> field_simp

theorem scaled (x : Plane) (s : ℝ)
    (t : s • polarPoint (√11) 1 x ∈ e.target) :
    normal e (place e s x) =
      ((s * √x.2 : ℝ) : ℂ) * Complex.exp ((x.1:ℂ)*Complex.I) := by
  rw [normal,place,Function.comp_apply,e.right_inv t,linear_value]
  apply Complex.ext <;> simp [polarPoint,ellipse,ellipseX,ellipseY,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] <;> field_simp

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
