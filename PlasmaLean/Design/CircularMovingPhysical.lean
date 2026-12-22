/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSelect
public import PlasmaLean.Design.CircularMovingTrace
public import PlasmaLean.Design.CircularMovingAngle
public import PlasmaLean.Design.CircularJumpAngleStack

/-! # A separated exterior trace of zero period on a physical torus -/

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

open Stress PhaseData
open scoped Classical

open scoped RealInnerProductSpace

theorem marked_meridian {K : Map3} {G : Space → Space} {x β : ℝ}
    (a : MarkedSeed K (G ∘ K) x β) (L u : ℝ) :
    meridional K (L • G) u = L*(2*π*β) := by
  change (∫ s in (0:ℝ)..2*π, ⟪L • (G ∘ K) (s,u), fderiv ℝ K (s,u) (1,0)⟫) = _
  have cf : ContDiff ℝ 1 a.F := a.af.contDiff
  let g := fun s => L * a.F (s,u)
  have c : ContDiff ℝ 1 g := contDiff_const.mul (cf.comp (contDiff_id.prodMk contDiff_const))
  have eq : (fun s => ⟪L • (G ∘ K) (s,u), fderiv ℝ K (s,u) (1,0)⟫) = deriv g := by
    funext s
    rw [real_inner_smul_left,a.pot]
    have d : HasDerivAt (fun t => (t,u)) (1,0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s u)
    exact (((cf.differentiable one_ne_zero (s,u)).hasFDerivAt.comp_hasDerivAt s d).const_mul L).deriv.symm
  have same := a.fx 0 u
  rw [zero_add] at same
  rw [eq,intervalIntegral.integral_deriv_eq_sub (fun x _ => c.differentiable one_ne_zero x)
    ((c.continuous_deriv le_rfl).intervalIntegrable _ _)]
  unfold g

  rw [same]
  ring

theorem separated_trace {K B : Map3} {x y β t m M : ℝ}
    (S : MetricSheet t m M β) (eq : S.g = induced K B)
    (seed : MarkedSeed K B x β) (h : Setup.Separated S.relative y x β) :
    ∃ tr : WindingTrace K B t y S.r 0, ∃ c : ℝ, 0 < c ∧ ∀ z (l : ℝ), c ≤ ‖tr.X z - l • B z‖ := by
  obtain ⟨g,ran,af,aa,ne⟩ := h
  have an := S.aff.unshift_analytic (H := S.g.H t) (V := S.g.V t) g af aa
  obtain ⟨tr,_,ea,_⟩ := S.trace_labels eq seed (S.aff.unshift g) (S.aff.unshift_inside S.U g ran)
    an.1 an.2
  have gap := moving_angle seed tr S.pos (by rw [ea]; exact ne)
  have ok : ∃ a : WindingTrace K B t y S.r (-β+β), ∃ c : ℝ, 0 < c ∧
      ∀ z (l : ℝ), c ≤ ‖a.X z - l • B z‖ := ⟨tr,gap⟩
  rwa [neg_add_cancel] at ok

end Persist
end PlasmaLean.Circular.Construction.Flow
