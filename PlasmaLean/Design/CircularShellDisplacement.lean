/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConstructionOuter
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Local inverse Lipschitz estimate at an immersion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open PhaseData

open scoped NNReal

theorem patch_bound {K : Plane → Space} {p : Plane} (sm : ContDiff ℝ 2 K)
    (inj : Function.Injective (fderiv ℝ K p)) :
    ∃ L : ℝ, 0 < L ∧ ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ L * dist (K x) (K y) := by
  let A := fderiv ℝ K p
  obtain ⟨N,hn,low⟩ := A.toLinearMap.injective_iff_antilipschitz.mp inj
  have d : HasStrictFDerivAt K A p := sm.contDiffAt.hasStrictFDerivAt
    (sm.differentiable (by norm_num) p).hasFDerivAt (by norm_num)
  obtain ⟨U,hu,app⟩ := d.approximates_deriv_on_nhds
    (Or.inr (by positivity : 0 < (2*N:ℝ≥0)⁻¹))
  have pn : 0 < (N:ℝ) := by exact_mod_cast hn
  refine ⟨2*N,by positivity,U,hu,?_⟩
  intro x hx y hy
  have l : ‖x-y‖ ≤ N * ‖A (x-y)‖ := by
    rw [map_sub,← dist_eq_norm,← dist_eq_norm]
    exact low.le_mul_dist x y
  have e := app x hx y hy
  simp only [NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_ofNat] at e
  have b := (norm_le_norm_sub_add (A (x-y)) (K x-K y))
  rw [norm_sub_rev] at b
  have r := l.trans (mul_le_mul_of_nonneg_left
    (b.trans (add_le_add_left e _)) pn.le)
  rw [dist_eq_norm,dist_eq_norm]
  field_simp at r
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist
