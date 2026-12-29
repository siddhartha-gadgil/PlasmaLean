/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDMatrix

/-! # Recovering material derivatives from the seven matrix rows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

abbrev Jet := (ℝ × Space) →L[ℝ] State

/-- Jet derivatives in spatial coordinate directions. -/
def column (d : Jet) (a : Fin 3) := d (0,coordVec a)

def contract (μ p γ : ℝ) (z : State) (d : Jet) (i : Index) :=
  ∑ a, ∑ j, crossTerm μ p γ a i j z * column d a j

theorem decompose (x : Space) : ∑ a, x a • coordVec a = x := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three,coordVec]

theorem evaluate_space (d : Jet) (x : Space) (i : Index) :
    ∑ a, x a * column d a i = d (0,x) i := by
  let g := d.comp (ContinuousLinearMap.inr ℝ ℝ Space)
  have h := congrFun (congrArg g (decompose x)) i
  rw [map_sum,Finset.sum_apply] at h
  simp only [map_smul,Pi.smul_apply,smul_eq_mul] at h
  exact h

theorem row (μ p ρ γ : ℝ) (χ : Space → ℝ) (x : Space) (m : χ x = 1)
    (z : State) (d : Jet) (i : Index) :
    (∑ a, ∑ j, matrix μ p ρ γ χ a i j x z * column d a j) =
      contract μ p γ z d i / metric μ p ρ γ i z - d (0,flow z) i := by
  rw [contract,Finset.sum_div,← evaluate_space,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [matrix,m,one_mul,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem advective (gas : Gas μ p ρ γ) (m : χ x = 1)
    (h : Cone.At (matrix μ p ρ γ χ) (Function.uncurry u) (t,x)) (i : Index) :
    let z := u t x
    let d := fderiv ℝ (Function.uncurry u) (t,x)
    metric μ p ρ γ i z * d (1,flow z) i = contract μ p γ z d i := by
  let z := u t x
  let d := fderiv ℝ (Function.uncurry u) (t,x)
  have b : d (1,0) i =
      ∑ a, ∑ j, matrix μ p ρ γ χ a i j x z * column d a j := h i
  rw [row μ p ρ γ χ x m] at b
  change metric μ p ρ γ i z * d (1,flow z) i = _
  rw [show ((1:ℝ),flow z) = ((1:ℝ),(0:Space)) + ((0:ℝ),flow z) by simp,
    map_add,Pi.add_apply,b,sub_add_cancel,mul_div_cancel₀ _ (metric_pos gas i z).ne']

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
