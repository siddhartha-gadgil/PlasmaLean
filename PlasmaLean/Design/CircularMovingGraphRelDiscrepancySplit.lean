/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyDynamics
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyReactionSample

/-! # Separating the physical source and compact approximation errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

variable {A L R ρ C : ℝ} {D : Set Space} {φ χ : Weight}
    {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {F Q : Fin 6 → Spacetime → Space → ℝ} {U : Spacetime → Values}

abbrev zone (A : ℝ) (D : Set Space) (R : ℝ) := sectionMeasure A D (closedBall 0 R)

def sourceCost (μ : Measure XP) (φ : Weight) (Q S : Fin 6 → Spacetime → Space → ℝ) :=
  ∑ i, ∫ y, test φ i y * difference Q S i y ∂μ

def residualCost (μ : Measure XP) (φ : Weight)
    (S : Fin 6 → Spacetime → Space → ℝ) (J : Fin 6 → XP → ℝ) :=
  ∑ i, ∫ y, test φ i y * |S i y.1 y.2 - J i y| ∂μ

def form (μ : Measure XP) (W M : Fin 6 → XP → ℝ) :=
  ∑ i, ∫ y, W i y * M i y ∂μ

def profileCost (μ : Measure XP) (H : Fin 6 → Spacetime → Space → ℝ)
    (χ : Weight) (W : Fin 6 → XP → ℝ) :=
  ∑ i, ∫ y, |W i y| * distanceTo H χ i y ∂μ

variable {S H : Fin 6 → Spacetime → Space → ℝ} {F₀ : Profile} {δ : ℝ}

theorem Local.residual (w : Local A D R φ)
    (a : ∀ i, Integrable (Function.uncurry (Q i)) (zone A D R))
    (b : ∀ i, Integrable (Function.uncurry (S i)) (zone A D R))
    (j : ∀ i, Integrable (forward m q rate δ U χ i) (zone A D R)) :
    errors A m q rate δ U Q φ χ ≤
      sourceCost (zone A D R) φ Q S + residualCost (zone A D R) φ S (forward m q rate δ U χ) := by
  choose B h using w.test_bound
  have v (i) := error_split (w.test_meas i) (ae_of_all (zone A D R) (h i))
    (fun y => w.nonneg i (unpack y)) (a i) (b i) (j i)
  rw [w.errors_eq (fun i => (v i).1),sourceCost,residualCost,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (v i).2

theorem Local.pairing_le (w : Local A D R φ) {B : ℝ}
    (mF : ∀ i, Measurable (Function.uncurry (F i)))
    (h : ∀ i, LimitBox B (H i)) (c : Test χ)
    (u : ∀ i, ∀ᵐ y ∂zone A D R, ‖F i y.1 y.2 - H i y.1 y.2‖ ≤ C)
    (j : ∀ i, Integrable (adjoint m q rate δ U φ i) (zone A D R)) :
    pairing A m q rate δ U F φ χ ≤
      form (zone A D R) (adjoint m q rate δ U φ) (difference F H) +
        profileCost (zone A D R) H χ (adjoint m q rate δ U φ) := by
  have t (i) : Measurable (test χ i) := (c.cont i).measurable.comp unpack.measurable
  choose N d using fun i => (c.supp i).exists_bound_of_continuous (c.cont i)
  have a (i) (y : XP) : ‖test χ i y - H i y.1 y.2‖ ≤ N i + B := by
    apply (norm_sub_le _ _).trans
    have b := (h i).2 y.1 y.2
    exact add_le_add (d i (unpack y)) ((Real.norm_of_nonneg b.1).trans_le b.2)
  have v (i) := pair_split (j i) (mF i) (h i).1 (t i) (u i) (ae_of_all _ (a i))
  rw [w.pair (fun i => (v i).1),form,profileCost,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  refine (v i).2.trans_eq (congrArg (_ + ·) ?_)
  exact integral_congr_ae (ae_of_all _ fun y => congrArg (_ * ·) (abs_sub_comm _ _))

theorem form_on_cap (h : L ≤ R) (W M : Fin 6 → XP → ℝ)
    (s : ∀ i y, y.2 ∉ closedBall 0 L → M i y = 0) :
    form (zone A D R) W M = form (zone A D L) W M := by
  apply Finset.sum_congr rfl
  intro i _
  symm
  exact (section_extend (F:=fun y => W i y * M i y) measurableSet_closedBall
    (closedBall_subset_closedBall h)
    (ae_of_all _ fun y hy => mul_eq_zero_of_right _ (s i y hy))).2

theorem Tests.split (z : Tests A m q rate δ F₀ F Q U) (w : Local A D R φ)
    (cap : L ≤ R) {B : ℝ} (c : ∀ i, ContDiff ℝ 1 (χ i)) (k : ∀ i, HasCompactSupport (χ i))
    (mF : ∀ i, Measurable (Function.uncurry (F i)))
    (h : ∀ i, LimitBox B (H i))
    (u : ∀ i, ∀ᵐ y ∂zone A D R, ‖F i y.1 y.2 - H i y.1 y.2‖ ≤ C)
    (s : ∀ i y, y.2 ∉ closedBall 0 L → difference F H i y = 0)
    (a : ∀ i, Integrable (Function.uncurry (Q i)) (zone A D R))
    (b : ∀ i, Integrable (Function.uncurry (S i)) (zone A D R))
    (j : ∀ i, Integrable (forward m q rate δ U χ i) (zone A D R))
    (l : ∀ i, Integrable (adjoint m q rate δ U φ i) (zone A D R)) :
    0 ≤ launch φ χ F₀ +
      (sourceCost (zone A D R) φ Q S + residualCost (zone A D R) φ S (forward m q rate δ U χ)) +
      (form (zone A D L) (adjoint m q rate δ U φ) (difference F H) +
        profileCost (zone A D R) H χ (adjoint m q rate δ U φ)) := by
  rw [← form_on_cap cap _ _ s]
  exact (z w.toProbe c k).trans (add_le_add (add_le_add le_rfl (w.residual a b j))
    (w.pairing_le mF h ⟨fun i => (c i).continuous,k⟩ u l))

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
