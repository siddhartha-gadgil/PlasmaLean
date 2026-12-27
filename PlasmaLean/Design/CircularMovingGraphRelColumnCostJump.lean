/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCostForce

/-! # Angular generator on the longitudinal current probe -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal

namespace Column

variable {m q : Fin 6 → ℝ} {σ C A L : ℝ} {j : Fin 3} {f : Total}
    {r : Fin 6 → ℝ → ℝ} {χ : Space → ℝ}

theorem MomentBound.probe_bounded (k : MomentBound m q σ j r L A)
    (c : Continuous χ) (u : HasCompactSupport χ) (t s : ℝ) :
    let G := Pulse.eval (probeW m q σ j t χ) s
    Continuous G ∧ ∃ M : ℝ, ∀ z : Phase, z.2.2 ∈ closedBall 0 L → ‖G z‖ ≤ M := by
  intro G
  let w := fun y : Species.Momentum => weight m q σ j y.1 y.2
  have cw : Continuous w := continuous_prod_of_discrete_left.mpr
    fun i => (weight_smooth k.pm k.mode i).continuous
  constructor
  · change Continuous (fun z : Phase => χ (z.1-(σ*(s-t)) • axis) * w z.2)
    fun_prop
  obtain ⟨M,b⟩ := u.exists_bound_of_continuous c
  refine ⟨M*A,fun z a => ?_⟩
  rw [show G z = χ (z.1-(σ*(s-t)) • axis) * w z.2 from rfl,norm_mul]
  exact mul_le_mul (b _) (k.smooth _ _ a).1 (norm_nonneg _) ((norm_nonneg _).trans (b 0))

theorem MomentBound.probe_int (k : MomentBound m q σ j r L A)
    (c : Continuous χ) (u : HasCompactSupport χ)
    (off : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f z = 0) (t s : ℝ) :
    Integrable (fun z => f z * Pulse.eval (probeW m q σ j t χ) s z) Species.ν := by
  obtain ⟨d,M,b⟩ := k.probe_bounded c u t s
  refine ((L1.integrable_coeFn f).norm.mul_const |M|).mono'
    ((Lp.aestronglyMeasurable f).mul d.aestronglyMeasurable) ?_
  filter_upwards [off] with z e
  by_cases a : z.2.2 ∈ closedBall (0:Space) L
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((b z a).trans (le_abs_self _)) (norm_nonneg _)
  simp [e a]

theorem MomentBound.jump (k : MomentBound m q σ j r L A)
    (c : Continuous χ) (u : HasCompactSupport χ)
    (h : ∀ i, Measurable (r i)) {δ : ℝ} (p : 0 < δ) (b : Box C f)
    (off : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f z = 0) (t s : ℝ) :
    |Pulse.moment (probeW m q σ j t χ) s ((multi h δ).generator 1 δ f)| ≤
      (|C| * A * capacity L) * ∫ x, |χ x| := by
  obtain ⟨d,_,l⟩ := k.probe_bounded c u t s
  rw [Pulse.moment,(Pulse.Retarded.adjoint_closed h δ off d l).2]
  refine product_cost (c.integrable_of_hasCompactSupport u) ((σ*(s-t)) • axis)
    (test_box b) off k.nonneg ?_
  intro z a n
  have v : AngleTest.operator (fun p => Pulse.eval (probeW m q σ j t χ) s (z.1,z.2.1,p))
      z.2.2 (r z.2.1 ‖z.2.2‖) δ = χ (z.1-(σ*(s-t)) • axis) *
      AngleTest.operator (weight m q σ j z.2.1) z.2.2 (r z.2.1 ‖z.2.2‖) δ := by
    simp only [Pulse.eval,probeW,AngleTest.operator,← Finset.mul_sum]
    ring
  rw [v,Real.norm_eq_abs,abs_mul]
  refine mul_le_mul_of_nonneg_left ((k.angular _ _ a n δ p).trans ?_) (abs_nonneg _)
  rw [mul_add,mul_one,← mul_div_assoc,mul_one]
  exact le_add_of_nonneg_left k.nonneg

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
