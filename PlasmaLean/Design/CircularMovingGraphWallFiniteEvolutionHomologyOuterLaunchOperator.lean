/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSpinRigid

/-! # Lifting time-dependent matrix fields to the fixed reference gap -/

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

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient
variable {d : ℝ × Space}


abbrev Op (D : Set Space) := ShellL2 D →L[ℝ] ShellL2 D

def Acts (D : Set Space) (C : Space → Matrix) (A : Op D) :=
  ∀ z : ShellL2 D, ⇑(A z) =ᵐ[volume.restrict D] fun x => C x (z x)

theorem Acts.pair {C : Space → Matrix} {A : Op D}
    (a : Acts D C A) (z w : ShellL2 D) :
    ⟪A z,w⟫ = ∫ x in D, ⟪C x (z x),w x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a z] with x h
  rw [h]

theorem Acts.toLp_pair {C : Space → Matrix} {A : Op D}
    (a : Acts D C A) (b : MemLp B 2 (volume.restrict D)) (v : MemLp V 2 (volume.restrict D)) :
    ⟪A (b.toLp B),v.toLp V⟫ = ∫ x in D, ⟪C x (B x),V x⟫ := by
  rw [a.pair]
  apply integral_congr_ae
  filter_upwards [b.coeFn_toLp,v.coeFn_toLp] with x h k
  rw [h,k]

structure OperatorPath (D : Set Space) (C : ℝ → Space → Matrix)
    (A : ℝ → Op D) (H : Op D) : Prop where
  path : HasDerivAt A H 0
  local_action : ∀ᶠ t in 𝓝 (0:ℝ), Acts D (C t) (A t)
  derivative : Acts D (fun x => deriv (fun t => C t x) 0) H

/-- No spatial regularity outside the reference gap is needed except in a
neighborhood of the initial time. A compact cutoff keeps the operator
family bounded even when the original motion is defined globally. -/
theorem operator_path {C : ℝ → Space → Matrix}
    (s : ∀ x, ContDiffAt ℝ 1 (Function.uncurry C) (0,x))
    (k : IsCompact (closure D)) (m : MeasurableSet D) :
    ∃ A H, OperatorPath D C A H := by
  obtain ⟨χ,d,b,_,e⟩ := Drift.cutoff_exists k isOpen_univ (subset_univ _)
  let F := fun t x => χ x • C t x
  have z (x : Space) (hx : x ∉ tsupport χ) : χ x = 0 := by
    exact by_contra fun i => hx (subset_tsupport χ i)
  have r (t : ℝ) (x : Space) (hx : x ∉ tsupport χ) : F t x = 0 := by
    dsimp only [F]
    rw [z x hx]
    ext1 y
    exact zero_smul ℝ (C t x y)
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, ContDiffAt ℝ 1 (Function.uncurry F) (t,x) := by
    let U := {y | ContDiffAt ℝ 1 (Function.uncurry C) y}
    have o : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h => ContDiffAt.eventually h (by simp)
    have i : {(0:ℝ)} ×ˢ tsupport χ ⊆ U := by
      rintro ⟨t,x⟩ ⟨rfl : t = 0,_⟩
      exact s x
    obtain ⟨A,B,u,_,v,w,g⟩ := generalized_tube_lemma isCompact_singleton b o i
    filter_upwards [u.mem_nhds (v (mem_singleton _))] with t ht x
    by_cases hx : x ∈ tsupport χ
    · have j : ContDiffAt ℝ 1 (Function.uncurry C) (t,x) := @g (t,x) ⟨ht,w hx⟩
      exact (((d.of_le (by norm_num : (1:ℕ∞ω) ≤ ∞)).comp contDiff_snd).contDiffAt).smul j
    refine (contDiffAt_const (c:=(0:Matrix))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx)] with y hy
    exact r _ _ hy
  obtain ⟨G,p,l⟩ := sup_regular F b r h
  have y := (p.differentiableAt one_ne_zero).hasDerivAt
  have g (x : Space) (hx : x ∈ D) : (fun t => G t x) =ᶠ[𝓝 (0:ℝ)] fun t => C t x := by
    filter_upwards [l] with t ht
    rw [ht]
    dsimp only [F]
    rw [(e x (subset_closure hx)).self_of_nhds]
    exact one_smul ℝ _
  have a : HasDerivAt (fun t => Persist.multiplier D (G t))
      (Persist.multiplier D (deriv G 0)) 0 :=
    (Persist.multiplier D).hasFDerivAt.comp_hasDerivAt 0 y
  refine ⟨_,_,a,?_,?_⟩
  · filter_upwards [l] with t ht z
    filter_upwards [multiplier_apply (G t) z,ae_restrict_mem m] with x h hx
    rw [h,ht]
    dsimp only [F]
    rw [(e x (subset_closure hx)).self_of_nhds]
    exact congrArg (fun L : Matrix => L (z x)) (one_smul ℝ _)
  intro z
  filter_upwards [multiplier_apply (deriv G 0) z,ae_restrict_mem m] with x h hx
  let ev : ShapeCoefficient →L[ℝ] Matrix := BoundedContinuousFunction.evalCLM ℝ x
  have i : HasDerivAt (fun t => G t x) (deriv G 0 x) 0 :=
    ev.hasFDerivAt.comp_hasDerivAt 0 y
  rw [h,← (i.congr_of_eventuallyEq (g x hx).symm).deriv]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
