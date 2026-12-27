/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupForcedCone
public import PlasmaLean.Design.CircularMovingGraphWaveZoneFrozen
public import PlasmaLean.Design.CircularMovingGraphBurnJointFamily
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

open Metric Vacuum

def curlPart (i : Fin 3) (f : Space → Fiber) (x : Space) :=
  block (coord i) (fderiv ℝ f x (coord i))

def curlPair (i : Fin 3) : Fiber →L[ℝ] Fiber →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => ((innerSL ℂ u).comp (blockL (coord i)).toContinuousLinearMap).restrictScalars ℝ
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp [← Complex.coe_smul] }

theorem integral_pair (B : Fiber →L[ℝ] Fiber →L[ℝ] ℂ) {f g : Space → Fiber}
    (c : Continuous f) (d : Continuous g) (k : HasCompactSupport g) :
    Integrable (fun x => B (f x) (g x)) := by
  apply ((B.continuous.comp c).clm_apply d).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro k
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx,map_zero]

theorem part_dual (i : Fin 3) (φ : Test) {g : Space → Fiber} (c : ContDiff ℝ 1 g)
    (k : HasCompactSupport g) :
    (∫ x, inner ℂ (φ x) (curlPart i g x)) = -(∫ x, inner ℂ (component i φ x) (g x)) := by
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ:=volume) (f:=⇑φ) (g:=g) (v:=coord i) (B:=curlPair i)
    (integral_pair _ (((φ.smooth 1).continuous_fderiv (by simp)).clm_apply continuous_const)
      c.continuous k)
    (integral_pair _ φ.continuous ((c.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((k.fderiv ℝ).comp_left (g:=fun a : Space →L[ℝ] Fiber => a (coord i)) rfl))
    (integral_pair _ φ.continuous c.continuous k)
    (fun x _ => φ.differentiable x) (fun x _ => c.differentiable (by simp) x)
  refine h.trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards with x
  rw [component_apply,(φ.differentiable x).lineDeriv_eq_fderiv,symm]
  rfl

def curlFull (g : Space → Fiber) :=
  curlPart 0 g + curlPart 1 g + curlPart 2 g

theorem curl_reg {g : Space → Fiber} (c : ContDiff ℝ 1 g) (k : HasCompactSupport g)
    (i : Fin 3) : Continuous (curlPart i g) ∧ HasCompactSupport (curlPart i g) := by
  let m := (blockL (coord i)).toContinuousLinearMap
  exact ⟨m.continuous.comp ((c.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=coord i))),
    (k.fderiv ℝ).comp_left (g:=fun a : Space →L[ℝ] Fiber => m (a (coord i))) (m.map_zero)⟩

theorem inner_int {f g : Space → Fiber} (c : Continuous f) (d : Continuous g)
    (k : HasCompactSupport g) : Integrable (fun x => inner ℂ (f x) (g x)) := by
  apply (c.inner d).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro k
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_right]

theorem classical_graph {g : Space → Fiber} (c : ContDiff ℝ 1 g) (k : HasCompactSupport g)
    {v w : State} (e : ∀ᵐ x, v x = g x) (b : ∀ᵐ x, w x = curlFull g x) :
    Graph v w := by
  apply graph_of_tests
  intro φ
  have p (i : Fin 3) := inner_int φ.continuous (curl_reg c k i).1 (curl_reg c k i).2
  have q (i : Fin 3) := inner_int (component i φ).continuous c.continuous k
  rw [L2.inner_def,L2.inner_def]
  have eq (ψ : Test) (z : State) (f : Space → Fiber) (a : ∀ᵐ x, z x = f x) :
      (∫ x, inner ℂ (ψ.toLp 2 volume x) (z x)) = ∫ x, inner ℂ (ψ x) (f x) := by
    apply integral_congr_ae
    filter_upwards [a,ψ.coeFn_toLp (p:=2) (by norm_num)] with x r s
    rw [r,s]
  rw [eq φ w _ b,eq _ v _ e]
  simp only [curlFull,curls,add_apply,Pi.add_apply,inner_add_left,inner_add_right]
  rw [integral_add (show Integrable (fun x => inner ℂ (φ x) (curlPart 0 g x) + inner ℂ (φ x) (curlPart 1 g x)) volume from (p 0).add (p 1)) (p 2),integral_add (p 0) (p 1),
    integral_add (show Integrable (fun x => inner ℂ (component 0 φ x) (g x) + inner ℂ (component 1 φ x) (g x)) volume from (q 0).add (q 1)) (q 2),integral_add (q 0) (q 1),
    part_dual _ _ c k,part_dual _ _ c k,part_dual _ _ c k]
  abel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
