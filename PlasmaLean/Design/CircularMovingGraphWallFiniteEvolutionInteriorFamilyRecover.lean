/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyData

/-! # Recovery on a prescribed common time interval -/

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

variable {C τ L : ℝ} {r : 0 < R}

/-- The physical equations on the entire prescribed window. Support,
range and smoothness assumptions are local to the working patch. -/
theorem system_on {K : Set Space} {f₀ : Profile Index} {P : ℝ → Space ≃ₜ Space}
    (gas : Gas μ p ρ γ) (q : 0 < τ) (pt : τ < T)
    (s : Solves (matrix μ p ρ γ χ) f₀ T u)
    (m : ∀ x ∈ Ω, χ x = 1) (z : ∀ x ∈ Ω, fieldDiv B x = 0)
    (init : EqOn f₀ (launch V B) Ω)
    (e : ∀ t ∈ Icc 0 τ, ∀ x ∈ Ω, |u t x den| ≤ 1/4)
    (h : Patch Ω K P (Icc 0 τ)) (f : Follows Ω (Icc 0 τ) P (U u)) :
    System Ω (Icc 0 τ) B μ p ρ γ (N u) (U u) (G u) := by
  let I := Icc 0 τ
  have p (t) (ht : t ∈ I) : |t| < T := by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt pt
  have g (t) (ht : t ∈ I) (x : Space) := s.smooth _ (p t ht) x
  have a (t) (ht : t ∈ I) (x : Space) := Cone.actual s (p t ht) x
  have zero : EqOn (G u 0) B Ω := by
    intro x hx
    rw [G,s.initial,init hx]
    rfl
  have g₀ (x : Space) (hx : x ∈ Ω) : fieldDiv (G u 0) x = 0 := by
    rw [fieldDiv,(zero.eventuallyEq_of_mem (h.op.mem_nhds hx)).fderiv_eq]
    exact z _ hx
  have law (t) (ht : t ∈ I) (x : Space) (hx : x ∈ Ω) :=
    induction gas (m _ hx) (g _ ht x) (a _ ht x)
  refine ⟨fun x hx => ⟨?_,zero hx⟩,fun t ht x _ =>
    (smooth_N (g _ ht x)).differentiableAt (by norm_num),fun t ht x _ =>
    (smooth_U (g _ ht x)).differentiableAt (by norm_num),fun t ht x _ =>
    (smooth_G (g _ ht x)).differentiableAt (by norm_num),?_,?_,?_,
    fun t ht x hx => mass gas (m _ hx) (g _ ht x) (a _ ht x) (e _ ht _ hx),law,
    fun t ht x hx => momentum gas (m _ hx) (g _ ht x) (a _ ht x) (e _ ht _ hx)⟩
  · rw [N,s.initial,init hx]
    exact number_pack _ _ _
  · intro t ht x hx
    have y : ContDiffAt ℝ 1 (N u t) x :=
      ((smooth_N (g _ ht x)).of_le (by norm_num)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    have n : 0 < N u t x := by rw [N,← clip_eq (e _ ht _ hx)]; exact clip_pos _
    exact (contDiffAt_const.mul (y.rpow contDiffAt_const n.ne')).contDiffWithinAt
  · intro t ht x _
    exact (((smooth_G (g _ ht x)).of_le (by norm_num)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  exact fun _ ht _ hx => Solenoidal.propagate
    (fun t jt x _ => smooth_U (g _ jt x)) (fun t jt x _ => smooth_G (g _ jt x))
    law h f (convex_Icc _ _) (left_mem_Icc.mpr q.le) g₀ ht hx

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
