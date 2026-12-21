/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyEquations
public import PlasmaLean.Design.CircularCauchyVertical
public import PlasmaLean.Design.CircularCauchyCurl

/-! # Propagating the last vacuum equation away from a graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

variable {h : Plane → ℝ} {B : Space → Space} {x : Plane}

theorem vacuum_near (ch : ContinuousAt h x)
    (sm : ∀ᶠ p in 𝓝 (face h x), ContDiffAt ℝ 2 B p ∧ fieldDiv B p = 0 ∧ transverse B p)
    (zero : ∀ᶠ y in 𝓝 x, curlZ B (face h y) = 0) :
    ∃ Ω, face h x ∈ Ω ∧ VacuumField Ω B := by
  have dv : ∀ᶠ p in 𝓝 (face h x), DifferentiableAt ℝ (curlZ B) p ∧
      fderiv ℝ (curlZ B) p (coordVec 2) = 0 := by
    filter_upwards [sm,sm.eventually_nhds] with p hp around
    refine ⟨?_,propagate_curl hp.1 (around.mono fun _ a => a.2.2)⟩
    have d := (hp.1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero
    have dd (i j : Fin 3) : DifferentiableAt ℝ (fun y => fderiv ℝ B y (coordVec i) j) p :=
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiableAt.comp p
        ((ContinuousLinearMap.apply ℝ Space (coordVec i)).differentiableAt.comp p d)
    exact (dd 0 1).sub (dd 1 0)
  obtain ⟨Ω,sub,op,mem⟩ := _root_.mem_nhds_iff.mp (sm.and (vertical_constant ch zero dv))
  refine ⟨Ω,mem,op,fun p hp => (sub hp).1.1.contDiffWithinAt,fun _ hp => (sub hp).1.2.1,?_⟩
  intro p hp
  obtain ⟨a,b⟩ := (sub hp).1.2.2
  have c := sub_eq_zero.mp (sub hp).2
  apply (curlOp_eq_zero_iff _).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm

end Cauchy

end PlasmaLean.Circular.Construction.Flow
