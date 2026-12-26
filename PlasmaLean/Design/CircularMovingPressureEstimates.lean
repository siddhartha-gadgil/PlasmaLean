/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRegularCokernel
public import PlasmaLean.Design.CircularMovingParametrix
public import PlasmaLean.Design.CircularMovingApproxFredholm
public import PlasmaLean.Design.CircularMovingPressureSymbol

/-! # Two sufficient analytic criteria for the shape derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace




variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A shift by an approximable operator, or left and right parametrices.
The transpose of the iterated right error must produce regular test functions. -/
def PressureEstimates (L : X →L[ℝ] Y) (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) : Prop :=
  (∃ U : X →L[ℝ] Y, U.IsInvertible ∧
    L - U ∈ closure {F : X →L[ℝ] Y | FiniteDimensional ℝ F.range}) ∨
  ∃ (P R : Y →L[ℝ] X) (A : X →L[ℝ] X) (K : Y →L[ℝ] Y) (m n : ℕ),
    (∀ x, P (L x) = x - A x) ∧ IsCompactOperator (A^m) ∧
    (∀ y, L (R y) = y - K y) ∧
    ∀ ℓ : Y →L[ℝ] ℝ, ∃ g, ∀ y, ℓ ((K^n) y) = B g y

theorem PressureEstimates.fredholm [CompleteSpace X] [CompleteSpace Y]
    {L : X →L[ℝ] Y} {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ} (h : PressureEstimates L B)
    (symm : ∀ x g, B x (L g) = B g (L x)) (inj : Function.Injective B)
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0) :
    L.IsFredholm ∧ Module.finrank ℝ L.ker = Module.finrank ℝ (Y ⧸ L.range) := by
  rcases h with ⟨U,hu,k⟩ | ⟨P,R,A,K,m,n,left,compact,right,smooth⟩
  · exact approx_fredholm hu k
  obtain ⟨fk,cl⟩ := left_peetre_pow left m compact
  have reg (ℓ : Y →L[ℝ] ℝ) (van : ∀ x, ℓ (L x) = 0) : ∃ g, ∀ y, ℓ y = B g y :=
    right_regular right B n smooth ℓ (by rintro _ ⟨x,rfl⟩; exact van x)
  obtain ⟨fc,idx⟩ := regular_cokernel cl fk B symm inj sep reg
  exact ⟨closed_fredholm L cl fk fc,idx⟩

end PlasmaLean.Circular.Construction.Flow.Persist
