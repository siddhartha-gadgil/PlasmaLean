/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistAnnulus

/-! # Straightening a winding trace in both angular variables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {K B : Plane → Space} {t x r b : ℝ}

def relabel (g : Plane → ℝ) (q : Plane) : Plane := (g q,q.2)

theorem straight (a : WindingTrace K B t x r b) (pr : 0 < r)
    (ak : AnalyticOnNhd ℝ K univ) {g : Plane → ℝ} (ag : AnalyticOnNhd ℝ g univ)
    (right : ∀ q : Plane, a.A (g q,q.2) = q.1) (q : Plane) :
    ∃ w : ℝ, r ≤ w ∧ fderiv ℝ (K ∘ relabel g) q (x,1) = w⁻¹ • a.X (relabel g q) := by
  let u := relabel g q
  obtain ⟨v,w,pw,h,e⟩ := a.flow u
  have nw := (pr.trans_le pw).ne'
  have dg : DifferentiableAt ℝ g q := (ag q trivial).differentiableAt
  have du : HasFDerivAt (relabel g)
      ((fderiv ℝ g q).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    dg.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have da := (a.aa u trivial).differentiableAt.hasFDerivAt.comp q du
  rw [show a.A ∘ relabel g = Prod.fst from funext right] at da
  let m := fderiv ℝ g q (x,1)
  have l : fderiv ℝ a.A u (m,1) = x := by
    exact DFunLike.congr_fun (da.unique (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt) (x,1)
  have eq : w*m = v := by
    have lin : (w*m-v) • ((1,0) : Plane) = w • (m,1) - (v,w) := by ext <;> simp
    have z := congrArg (fderiv ℝ a.A u) lin
    rw [map_smul,map_sub,map_smul,l,e,smul_eq_mul,smul_eq_mul,mul_comm w x,sub_self] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
      (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (a.jac u).1)))
  refine ⟨w,pw,?_⟩
  rw [((ak u trivial).differentiableAt.hasFDerivAt.comp q du).fderiv]
  change fderiv ℝ K u (m,1) = w⁻¹ • a.X u
  rw [← h,← map_smul,show w⁻¹ • ((v,w) : Plane) = (m,1) by
    ext <;> simp [← eq,nw] ]

end Persist

end PlasmaLean.Circular.Construction.Flow
