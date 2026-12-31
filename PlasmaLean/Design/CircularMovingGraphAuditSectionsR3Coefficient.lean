/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Small

/-! # Identification of the quadratic angular coefficient after changing scale -/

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
  {e : OpenPartialHomeomorph Plane Plane} {E : ℝ → Plane → Plane}

/-- On the closed action strip the remainder after the constant rotation
and quadratic twist is uniformly little-o of s², in both coordinates. -/
def Coefficient (T : ℝ → Plane → Plane) (τ : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : Plane, x.2 ∈ Icc 1 5 →
    ‖T s x - (x.1+2*π*omega+s^2*τ*x.2,x.2)‖ < ε*s^2

theorem Chart.coefficient (c : Chart F A B τ e E) (b : 0 < B) :
    Coefficient (family τ B E) (τ/B^2) := by
  intro ε hε
  have small := (c.small 2 (ε*B^2) (by positivity)).filter_mono (nhdsGT_le_nhdsNE 0)
  obtain ⟨δ,hδ,m⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp small
  apply (nhdsGT_basis (0:ℝ)).eventually_iff.mpr
  refine ⟨δ*B,mul_pos hδ b,?_⟩
  intro s hs x hx
  have pos := div_pos hs.1 b
  have j := m (show s/B ∈ Ioo (0:ℝ) δ from ⟨pos,(div_lt_iff₀ b).mpr hs.2⟩)
  have h := (j.global x hx).2 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at h
  have eq : family τ B E s x - (x.1+2*π*omega+s^2*(τ/B^2)*x.2,x.2) =
      (s/B)^2 • E (s/B) x := by
    ext <;> simp [family,twistStep,div_pow]
    ring
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (mul_lt_mul_of_pos_left h (sq_pos_of_pos pos)).trans_eq ?_
  field_simp

/-- The uniform estimate is formulated using distance to the entire integer set. -/
theorem distance_bound {u v : ℝ} (h : ∀ k : ℤ, u ≤ |v-k|) :
    u ≤ infDist v (range (Int.cast : ℤ → ℝ)) := by
  apply (le_infDist (range_nonempty _)).mpr
  rintro _ ⟨k,rfl⟩
  rw [Real.dist_eq]
  exact h k

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
