/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelProductMeasure
public import PlasmaLean.Design.CircularMovingGraphRelLedger
public import PlasmaLean.Design.CircularMovingGraphRelIsotropic


/-! # Weak production and removal for momentum distributions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

namespace Emitter

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {out : Z → Space} {b : Z → ℝ} {t : ℝ} {a : ℝ}

variable {g : ℝ → Z → ℝ} {φ : Space → ℝ} {B : ℝ}

def Weak (a : ℝ) (birth inventory : ℝ → Measure Space) : Prop :=
  (∀ t, IsFiniteMeasure (birth t)) ∧ (∀ t, IsFiniteMeasure (inventory t)) ∧
    ∀ φ : Space → ℝ, Measurable φ → (∃ M : ℝ, ∀ p, ‖φ p‖ ≤ M) →
      let F := fun t => ∫ p, φ p ∂birth t
      let Y := fun t => ∫ p, φ p ∂inventory t
      Continuous F ∧ ContinuousOn Y (Icc 0 10) ∧
      ∀ t ∈ Icc (0:ℝ) 10, Y t = ∫ r in (0:ℝ)..t, F r - a*Y r

theorem Source.identify (s : Source out g) (pa : 0 ≤ a) (m : Measurable φ)
    (pb : 0 ≤ B) (b₀ : ActiveBound out g φ B) {Y : ℝ → ℝ} (zero : Y 0 = 0)
    (eq : ∀ r ∈ Icc (0:ℝ) 10, HasDerivAt Y
      ((∫ p, φ p ∂cloud μ out (g r)) - a*Y r) r)
    (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ p, φ p ∂store μ out g a t) = Y t := by
  have d (r) (h : r ∈ Icc (0:ℝ) 10) :
      HasDerivAt (fun z => exp (a*z)*Y z) (exp (a*r)*(∫ p, φ p ∂cloud μ out (g r))) r := by
    convert (((hasDerivAt_id' r).const_mul a).exp.mul (eq r h)) using 1
    ring
  have cc := s.source_cont (μ := μ) m pb b₀
  have c : Continuous fun r => exp (a*r) * (∫ p, φ p ∂cloud μ out (g r)) :=
    Continuous.mul (by fun_prop) cc
  have w := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => d z (Icc_subset_Icc_right ht.2
      (by rwa [uIcc_of_le ht.1] at hz : z ∈ Icc 0 t))) (c.intervalIntegrable 0 t)
  rw [s.formula pa m pb b₀ ht.1,w,zero,mul_zero,sub_zero,← mul_assoc,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem Source.evolves (s : Source out g) (pa : 0 ≤ a) :
    Weak a (fun t => cloud μ out (g t)) (store μ out g a) := by
  refine ⟨fun t => cloud_finite (C := 1) (ae_of_all _ fun z => (s.capped t z).2),
    fun _ => s.finite pa,?_⟩
  rintro φ m ⟨M,k⟩ F Y
  have p : 0 ≤ M := (norm_nonneg _).trans (k 0)
  have b : ActiveBound out g φ M := fun _ _ _ => k _
  have c : Continuous F := s.source_cont m p b
  obtain ⟨y,z,cy,de⟩ := PlasmaLean.Circular.Construction.Flow.Persist.Burn.reservoir_exists a (by norm_num : (0:ℝ) ≤ 10) c.continuousOn
  have idy : EqOn Y y (Icc 0 10) := fun _ h => s.identify pa m p b z de h
  refine ⟨c,cy.continuousOn.congr idy,fun t ht => ?_⟩
  have sub : Set.uIcc 0 t ⊆ Icc (0:ℝ) 10 := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => de x (sub hx)) ((c.sub (continuous_const.mul cy)).intervalIntegrable 0 t)
  rw [idy ht]
  refine Eq.trans ?_ (intervalIntegral.integral_congr (f := fun x => F x - a*y x)
    (fun x hx => by dsimp; rw [idy (sub hx)]))
  simpa [z] using e.symm

end Emitter
end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
