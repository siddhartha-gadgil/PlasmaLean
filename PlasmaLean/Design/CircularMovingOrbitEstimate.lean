/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitMass
public import PlasmaLean.Design.CircularMovingJetPair

/-! # Combining the derivative estimates for translated energy terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Filter Topology



open Set Fields CoilControl.SmoothBoundary
open scoped ContDiff RealInnerProductSpace

/-- A derivative of any order costs only the two half-order mode weights. -/
structure OrbitEstimate (f : (Bool × FaceMode) → (Bool × FaceMode) → ℝ → ℝ) : Prop where
  smooth : ∀ k l, ContDiffAt ℝ ∞ (f k l) 0
  bound : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k l, |iteratedDeriv n (f k l) 0| ≤
    C * (Real.sqrt (R k.2 0) * Real.sqrt (R l.2 0))

variable {f g : (Bool × FaceMode) → (Bool × FaceMode) → ℝ → ℝ}

theorem OrbitEstimate.add (h : OrbitEstimate f) (j : OrbitEstimate g) :
    OrbitEstimate (fun k l t => f k l t + g k l t) := by
  refine ⟨fun k l => (h.smooth k l).add (j.smooth k l),?_⟩
  intro n
  obtain ⟨C,pc,c⟩ := h.bound n
  obtain ⟨D,pd,d⟩ := j.bound n
  refine ⟨C+D,add_nonneg pc pd,fun k l => ?_⟩
  rw [iteratedDeriv_fun_add ((h.smooth k l).of_le (by simp))
    ((j.smooth k l).of_le (by simp)),add_mul]
  exact (abs_add_le _ _).trans (add_le_add (c k l) (d k l))

/-- The neighborhood of equality may depend on the two modes. -/
theorem OrbitEstimate.congr (h : OrbitEstimate f) (e : ∀ k l, f k l =ᶠ[𝓝 0] g k l) :
    OrbitEstimate g := by
  refine ⟨fun k l => (h.smooth k l).congr_of_eventuallyEq (e k l).symm,?_⟩
  intro n
  obtain ⟨C,pc,c⟩ := h.bound n
  exact ⟨C,pc,fun k l => by rw [← (e k l).iteratedDeriv_eq n]; exact c k l⟩

theorem orbitMass_estimate (i : CurvedFace) (s : ℕ) (side : Bool) (e : Plane) :
    OrbitEstimate (orbitMass i s side e) :=
  ⟨orbitMass_smooth i s side e,orbitMass_bound i s side e⟩

theorem metric_estimate (P : AmbientShift) (U : Set Space)
    {F : Bool × FaceMode → ℝ → gradientSpace U}
    (h : JetBound (fun k : Bool × FaceMode => Real.sqrt (R k.2 0)) F) :
    OrbitEstimate (fun k l t => ⟪F k t,(P.metricOperator U t).inverse (F l t)⟫) :=
  ⟨h.pair_smooth (P.metricOperator_smooth U).contDiffAt (P.metricOperator_invertible U),
   h.pair_bound (fun _ => Real.sqrt_nonneg _) (P.metricOperator_smooth U).contDiffAt
     (P.metricOperator_invertible U)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
