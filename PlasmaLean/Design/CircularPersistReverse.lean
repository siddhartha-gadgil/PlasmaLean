/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistDynamics

/-! # Reversing the physical winding coordinate in the section chart -/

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

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {B : Plane → Space} {t x r b : ℝ} {g : Plane → ℝ} {V : Set Space} {W : Space → Space}

theorem reverse_label (a : WindingTrace (torusMap R z) B t x r b)
    (ag : AnalyticOnNhd ℝ g univ) (right : ∀ q : Plane, a.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (a.A q,q.2) = q.1) (α : ℝ) :
    let h := fun u => -g (-u,0) - α
    AnalyticOnNhd ℝ h univ ∧ (∀ u, h (u+2*π) = h u + 2*π) ∧
      ∀ u, deriv h u ∈ Icc (1/2:ℝ) 2 := by
  have an : AnalyticOnNhd ℝ (fun u => g (-u,0)) univ := fun u _ =>
    (ag (-u,0) trivial).comp (f := fun y => (-y,0)) (analyticAt_id.neg.prod analyticAt_const)
  refine ⟨fun u _ => (an u trivial).neg.sub analyticAt_const,?_,?_⟩
  · intro u
    have e := (label_periods a right left).1 (-(u+2*π)) 0
    rw [show -(u+2*π)+2*π = -u by ring] at e
    dsimp
    linarith
  intro u
  let m := fun y => g (-y,0)
  have dm := (an u trivial).differentiableAt.hasDerivAt
  let q := (m u,(0:ℝ))
  have d := (a.aa q trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt u
    (dm.prodMk (hasDerivAt_const u (0:ℝ)))
  have e : a.A ∘ (fun y => (g (-y,0),(0:ℝ))) = fun y => -y :=
    funext fun y => right (-y,0)
  rw [e] at d
  have k : fderiv ℝ a.A q (deriv m u,0) = -1 := d.unique (hasDerivAt_id' u).neg
  rw [show ((deriv m u,0) : Plane) = deriv m u • ((1,0) : Plane) by simp,
    map_smul,smul_eq_mul] at k
  have j : -deriv m u = 1 / fderiv ℝ a.A q (1,0) := by
    apply (eq_div_iff (by linarith [(a.jac q).1] : fderiv ℝ a.A q (1,0) ≠ 0)).mpr
    linarith
  have pos : 0 < fderiv ℝ a.A q (1,0) := by linarith [(a.jac q).1]
  rw [deriv_sub_const,deriv.fun_neg]
  change -deriv m u ∈ _
  rw [j]
  exact ⟨(le_div_iff₀ pos).mpr (by linarith [(a.jac q).2]),
    (div_le_iff₀ pos).mpr (by linarith [(a.jac q).1])⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
