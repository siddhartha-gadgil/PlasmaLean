/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfLift

/-! # The surface and volume estimates with the same constant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

variable {i : CurvedFace} {N Ω : Set Space} {σ : ℝ}
    {X : Map3} {Q : Space → Space} {u : Space → ℝ}

variable {A B C : ℝ}


/-- Pass from the full closed-test equality to the localized one. Each
other surface either misses the open neighborhood or has height zero there.
The signs on these other surfaces need no convention for this localization. -/
theorem Balance.of_closed_tests {ι : Type*} [Fintype ι]
    (j : ι → CurvedFace) (g : ι → Label) (Z : ι → Map3) (ε : ι → ℝ)
    (hq : MemLp Q 2 (volume.restrict Ω)) (hs : σ ^ 2 = 1)
    (zero : ∀ k, ∀ᵐ q ∂cellMeasure, (j k).toTestFace.map q ∈ N → g k q = 0)
    (full : ∀ T : Space → Space, ClosedTest (closure Ω) T →
      (∫ x in Ω, ⟪T x,Q x⟫) = σ * i.loadWork f (i.area • X) T +
        ∑ k, ε k * (j k).loadWork (g k) ((j k).area • Z k) T) :
    Balance i N Ω f X Q σ := by
  refine ⟨hq,hs,?_⟩
  intro T ht st
  rw [full T ht]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro k _
  apply mul_eq_zero_of_right
  unfold loadWork
  apply integral_eq_zero_of_ae
  filter_upwards [zero k] with q e
  rw [Pi.zero_apply]
  by_cases a : (j k).toTestFace.map q ∈ N
  · rw [e a,zero_mul]
  have z : T ((j k).toTestFace.map q) = 0 := by
    by_contra n
    exact a (st (subset_closure (show (j k).toTestFace.map q ∈ Function.support T from n)))
  rw [z,inner_zero_right,mul_zero]

theorem Lift.controls (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N)
    (ex : Lift i N C) (h : Square f) (a : Continuous X)
    (bal : Balance i N Ω f X Q σ) (proj : Projects i X U) :
    Tests f (i.area • U) (C^2 * bulk Ω Q) := by
  intro w c p
  obtain ⟨u,cu,k,s,t,b⟩ := ex w c p
  rw [← t,← read op sub h a bal proj cu]
  refine (bal.bound cu k s).trans ?_
  have e := (SmoothBoundary.dirichlet_bound (cu.of_le (by norm_num)) k Ω).trans b
  rw [t]
  exact (mul_le_mul_of_nonneg_left e (bulk_nonneg _ _)).trans_eq (by ring)

theorem Tests.mono (t : Tests f U E) (le : E ≤ M) : Tests f U M := by
  intro w c p
  have nn : 0 ≤ halfCost (loadCoeff w) :=
    tsum_nonneg fun k => mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _)
  exact (t w c p).trans (mul_le_mul_of_nonneg_right le nn)

/-- Any Dirichlet extension constant for smooth intrinsic tests can be used.
The two squared response bounds are kept separate, avoiding a factor of two. -/
theorem Lift.halfflux {Ω₁ Ω₂ : Set Space} {Q₁ Q₂ : Space → Space} {Y : Map3}
    (g : Geometry i A) (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N)
    (ex : Lift i N C) (frame : BoundedFrame U V B) (h : Square f)
    (cx : Continuous X) (cy : Continuous Y)
    (px : Projects i X U) (py : Projects i Y V)
    (a : Balance i N Ω₁ f X Q₁ (-1)) (b : Balance i N Ω₂ f Y Q₂ 1) :
    Estimate f (C₀ A B * C^2 * (bulk Ω₁ Q₁ + bulk Ω₂ Q₂) + C₀ A B * weightedRow i f f) := by
  have x := ex.controls op sub h cx a px
  have y := ex.controls op sub h cy b py
  have p := mul_nonneg (sq_nonneg C) (add_nonneg (bulk_nonneg Ω₁ Q₁) (bulk_nonneg Ω₂ Q₂))
  rw [mul_assoc]
  apply physical g h p
  exact intrinsic h (g.control frame) (x.mono (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (bulk_nonneg _ _)) (sq_nonneg _)))
    (y.mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (bulk_nonneg _ _)) (sq_nonneg _))) p

/-- The same C₀ works for both estimates. The open neighborhood can be chosen
after C₀. Its C is fixed before the fields, heights and adjacent regions. -/
theorem surface (i : CurvedFace) (B : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ (U V : Plane → Plane) (f : Label) (m : ℝ),
        BoundedFrame U V B → Square f → Hypothesis i f U V m →
        Estimate f (C₀ * (m^2 + weightedRow i f f))) ∧
      ∀ N : Set Space, IsOpen N → range i.toTestFace.map ⊆ N →
      ∃ C : ℝ, 0 < C ∧ Lift i N C ∧
        ∀ (Ω₁ Ω₂ : Set Space) (Q₁ Q₂ : Space → Space) (X Y : Map3)
          (U V : Plane → Plane) (f : Label),
          BoundedFrame U V B → Square f → Continuous X → Continuous Y →
          Projects i X U → Projects i Y V →
          Balance i N Ω₁ f X Q₁ (-1) → Balance i N Ω₂ f Y Q₂ 1 →
          Estimate f (C₀ * C^2 * (bulk Ω₁ Q₁ + bulk Ω₂ Q₂) + C₀ * weightedRow i f f) := by
  obtain ⟨A,g⟩ := geometry i
  refine ⟨C₀ A B,C₀_pos g B,?_,?_⟩
  · intro U V f m u h pair
    rw [mul_add]
    exact (half g u h pair).2
  intro N op sub
  obtain ⟨C,pc,ex⟩ := lift op sub
  exact ⟨C,pc,ex,fun _ _ _ _ _ _ _ _ _ => ex.halfflux g op sub⟩

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
