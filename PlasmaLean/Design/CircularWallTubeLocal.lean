/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallVacuumPair

/-! # Local injectivity of the normal tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

open scoped RealInnerProductSpace

open scoped NNReal RealInnerProductSpace
namespace CurvedFace

def tube (i : CurvedFace) (p : BoxPoint) := i.ray p.2 p.1

theorem tube_analytic (i : CurvedFace) (an : AnalyticOnNhd ℝ i.N univ) :
    AnalyticOnNhd ℝ i.tube univ := by
  intro p _
  exact ((i.ak p.2 trivial).comp analyticAt_snd).add
    (analyticAt_fst.smul ((an p.2 trivial).neg.comp analyticAt_snd))

theorem tube_deriv (i : CurvedFace) (an : AnalyticOnNhd ℝ i.N univ) (q : Plane)
    (v : BoxPoint) : fderiv ℝ i.tube (0,q) v =
      fderiv ℝ i.toTestFace.map q v.2 + v.1 • (-i.N q) := by
  have dk := (i.ak q trivial).differentiableAt.hasFDerivAt.comp ((0:ℝ),q)
    (hasFDerivAt_snd (𝕜 := ℝ))
  have dn := (an q trivial).differentiableAt.hasFDerivAt.neg.comp ((0:ℝ),q)
    (hasFDerivAt_snd (𝕜 := ℝ))
  have dt := dk.add ((hasFDerivAt_fst (𝕜 := ℝ)).smul dn)
  have e : fderiv ℝ i.tube (0,q) = _ := dt.fderiv
  rw [e]
  simp [TestFace.map]

theorem tube_imm (i : CurvedFace) (an : AnalyticOnNhd ℝ i.N univ) (q : Plane) :
    Function.Injective (fderiv ℝ i.tube (0,q)) := by
  intro v w eq
  rw [tube_deriv i an,tube_deriv i an] at eq
  have e := congrArg (fun y => ⟪y,i.N q⟫) eq
  simp only [inner_add_left,i.normal,real_inner_smul_left,inner_neg_left,
    real_inner_self_eq_norm_sq,i.unit,one_pow,zero_add,mul_neg,mul_one,neg_inj] at e
  rw [e] at eq
  exact Prod.ext e (i.emb.immersion q (add_right_cancel eq))

theorem tube_local (i : CurvedFace) (an : AnalyticOnNhd ℝ i.N univ) (q : Plane) :
    ∃ U ∈ 𝓝 ((0:ℝ),q), InjOn i.tube U := by
  let A := fderiv ℝ i.tube (0,q)
  obtain ⟨N,hn,low⟩ := A.toLinearMap.injective_iff_antilipschitz.mp (i.tube_imm an q)
  have d : HasStrictFDerivAt i.tube A (0,q) :=
    (i.tube_analytic an _ trivial).hasStrictFDerivAt
  obtain ⟨U,hu,app⟩ := d.approximates_deriv_on_nhds
    (Or.inr (by positivity : 0 < (2*N:ℝ≥0)⁻¹))
  have pn : 0 < (N:ℝ) := by exact_mod_cast hn
  refine ⟨U,hu,?_⟩
  intro x hx y hy e
  have a := app x hx y hy
  simp only [e,sub_self,zero_sub,norm_neg,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_ofNat] at a
  have b : ‖x-y‖ ≤ N * ‖A (x-y)‖ := by
    rw [map_sub,← dist_eq_norm,← dist_eq_norm]
    exact low.le_mul_dist x y
  have c := b.trans (mul_le_mul_of_nonneg_left a pn.le)
  field_simp at c
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

end CurvedFace
end Persist

end PlasmaLean.Circular.Construction.Flow
