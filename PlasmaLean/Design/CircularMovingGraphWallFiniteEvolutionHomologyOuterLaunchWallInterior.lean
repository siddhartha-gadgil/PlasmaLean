/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchWallCut

/-! # Interior test approximants on an arbitrary bounded open vessel -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {D W : Set Space} {V Y Z : Space → Space} {R : ℝ}


theorem interior_tests (k : IsCompact (closure W)) (o : IsOpen W)
    (v : ContDiff ℝ 1 V) (z : EqOn V 0 Wᶜ) :
    ∃ X : ℕ → Space → Space, (∀ n, ContDiff ℝ 1 (X n) ∧ tsupport (X n) ⊆ W) ∧
    (∃ C : ℝ, ∀ n x, x ∈ W → ‖fderiv ℝ (X n) x‖ ≤ C) ∧
    ∀ x ∈ W, ∀ᶠ p : ℕ × Space in atTop ×ˢ 𝓝 x, X p.1 p.2 = V p.2 := by
  obtain ⟨φ,h,c,_⟩ := o.exists_contDiff_support_eq (n:=1)
  obtain ⟨B,b,e,d,R,r⟩ := target_cut
  let F := fun x => (V x,φ x)
  have f : ContDiff ℝ 1 F := v.prodMk c
  let X := truncateWall V B F
  refine ⟨X,fun n => ⟨?_,?_⟩,truncate_bound v f b k r,fun x hx => ?_⟩
  · exact v.sub ((b.comp (f.const_smul ((n:ℝ)+1))).const_smul ((n:ℝ)+1)⁻¹)
  · intro x hx
    by_contra w
    have q : φ x = 0 := by
      by_contra m
      exact w (h ▸ (show x ∈ Function.support φ from m))
    let t := (n:ℝ)+1
    have p : 0 < t := by unfold t; positivity
    have l : ∀ᶠ y in 𝓝 x, ‖t • F y‖ < 1 :=
      (f.continuous.const_smul t).norm.continuousAt.eventually
        (gt_mem_nhds (show ‖t • F x‖ < 1 by simp [F,z w,q]))
    revert hx
    rw [tsupport,mem_closure_iff_frequently]
    apply not_frequently.mpr
    filter_upwards [l] with y i
    apply not_not.mpr
    change V y - t⁻¹ • B (t • F y) = 0
    rw [e _ i,Prod.smul_fst,inv_smul_smul₀ p.ne']
    exact sub_self _
  have m : φ x ≠ 0 := by
    change x ∈ Function.support φ
    rwa [h]
  have y : 0 < ‖F x‖ := norm_pos_iff.mpr fun g => m (congrArg Prod.snd g)
  have a : Tendsto (fun p : ℕ × Space => 2 / ((p.1:ℝ)+1))
      (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    simpa only [Function.comp_def,← mul_div_assoc,mul_one,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)).comp
        (show Tendsto Prod.fst ((atTop:Filter ℕ) ×ˢ 𝓝 x) atTop from tendsto_fst)
  have j : Tendsto (fun p : ℕ × Space => ‖F p.2‖) (atTop ×ˢ 𝓝 x) (𝓝 ‖F x‖) :=
    (f.continuous.norm.tendsto _).comp tendsto_snd
  filter_upwards [a.eventually_lt j y] with p l
  let t := (p.1:ℝ)+1
  have w : 2 < ‖t • F p.2‖ := by
    have pt : 0 < t := by unfold t; positivity
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pt,mul_comm]
    exact (div_lt_iff₀ pt).mp l
  change V p.2 - t⁻¹ • B (t • F p.2) = V p.2
  rw [d _ w,smul_zero,sub_zero]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
