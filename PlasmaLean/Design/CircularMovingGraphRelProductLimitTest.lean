/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitControl

/-! # Convergence of arbitrary continuous phase tests in local cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

variable {P : Parameters} {R : ℝ} {s : Sensors} {v : ℕ → Mild.Cell} {u : Mild.Cell}
    {φ : Flight.Species.Momentum → ℝ}

/-- Momentum integral of a single test against a local six-species state. -/
def integralTest (ψ : Flight.Species.Momentum → ℝ) (z : Mild.Cell) :=
  ∫ y, z y * ψ y ∂Flight.Species.μ

/-- Every continuous momentum test is integrable against a stopped state. -/
theorem StoppedCell.integrable (h : StoppedCell P s R u)
    (c : ∀ i, Continuous (fun x => φ (i,x))) :
    Integrable (fun y => u y * φ y) Flight.Species.μ := by
  have m : Measurable φ := measurable_from_prod_countable_right (fun i => (c i).measurable)
  refine (integrable_prod_iff ((Lp.stronglyMeasurable u).aestronglyMeasurable.mul
    m.aestronglyMeasurable)).mpr ⟨ae_of_all _ fun i => ?_,
      integrable_count_iff.mpr (hasSum_fintype _).summable⟩
  have j := Measure.ae_count_iff.mp (L1.integrable_coeFn u).prod_right_ae i
  obtain ⟨B,b⟩ := (isCompact_closedBall (0:Space) R).exists_bound_of_continuousOn
    (c i).continuousOn
  refine (j.norm.mul_const B).mono' (j.aestronglyMeasurable.mul
    (c i).aestronglyMeasurable) ?_
  filter_upwards [species_ae h.support i] with x k
  by_cases a : x ∈ closedBall (0:Space) R
  · rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (b _ a) (norm_nonneg _)
  · simp [k a]

/-- A six-species test is a sum of the individual velocity averages. -/
theorem StoppedCell.split (h : StoppedCell P s R u)
    (c : ∀ i, Continuous (fun x => φ (i,x))) :
    integralTest φ u = ∑ i : Fin 6, ∫ x, φ (i,x) * u (i,x) := by
  rw [integralTest,integral_prod _ (h.integrable c),integral_count]
  simp only [mul_comm]

/-- Joint narrow convergence of all six physical species. -/
theorem CellLimit.whole (h : CellLimit P s R v u)
    (c : ∀ i, Continuous (fun x => φ (i,x))) :
    Reading v u (integralTest φ) := by
  unfold Reading
  simp_rw [fun n => (h.seq n).split c,h.limit.split c]
  exact tendsto_finsetSum _ (fun i _ => h.slot i (c i))

/-- Linearity of the tested integral on its domain of integrability,
including the representative change for addition in `L¹`. -/
theorem integralTest_add {w : Mild.Cell} (a : Integrable (fun y => u y * φ y) μ)
    (b : Integrable (fun y => w y * φ y) μ) :
    Integrable (fun y => (u+w : Mild.Cell) y * φ y) μ ∧
    integralTest φ (u+w) = integralTest φ u + integralTest φ w := by
  have e : (fun y => (u+w : Mild.Cell) y * φ y) =ᵐ[μ]
      fun y => u y * φ y + w y * φ y := by
    filter_upwards [Lp.coeFn_add u w] with y d
    rw [d,Pi.add_apply,add_mul]
  exact ⟨(a.add b).congr e.symm,(integral_congr_ae e).trans (integral_add a b)⟩

/-- Scalar linearity also respects equivalence classes. -/
theorem integralTest_smul (a : Integrable (fun y => u y * φ y) μ) (k : ℝ) :
    Integrable (fun y => (k • u : Mild.Cell) y * φ y) μ ∧
    integralTest φ (k • u) = k * integralTest φ u := by
  have e : (fun y => (k • u : Mild.Cell) y * φ y) =ᵐ[μ]
      fun y => k * (u y * φ y) := by
    filter_upwards [Lp.coeFn_smul k u] with y d
    rw [d,Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact ⟨(a.const_mul k).congr e.symm,(integral_congr_ae e).trans (integral_const_mul k _)⟩

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
