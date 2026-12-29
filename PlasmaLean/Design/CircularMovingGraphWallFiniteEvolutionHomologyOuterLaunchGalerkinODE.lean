/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticInterval

/-! # Local dynamics of the finite correction -/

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

namespace Galerkin

open Quadratic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℝ → E} {F : ℝ × E → E}


theorem gain {n : ℕ} (d : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (y t) t)
    (c : ContDiffAt ℝ (n:ℕ∞ω) y 0) : ContDiffAt ℝ ((n:ℕ∞ω)+1) x 0 := by
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  let L : E →L[ℝ] ℝ →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
  exact ⟨L ∘ y,⟨_,d,fun _ h => h.hasFDerivAt⟩,L.contDiff.contDiffAt.comp _ c⟩

theorem second_order [CompleteSpace E] (c : ContDiffAt ℝ 1 F 0) :
    ∃ x : ℝ → E, ContDiff ℝ 3 x ∧ x 0 = 0 ∧ deriv x 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), deriv (deriv x) t = F (t,x t) := by
  let H := fun p : ℝ × E × E => ((1:ℝ),p.2.2,F (p.1,p.2.1))
  have j : ContDiffAt ℝ 1 H 0 :=
    contDiffAt_const.prodMk (contDiffAt_snd.snd.prodMk
      (c.comp (f:=fun p : ℝ × E × E => (p.1,p.2.1)) 0
        (contDiffAt_fst.prodMk contDiffAt_snd.fst)))
  obtain ⟨y,h,ε,p,r⟩ := j.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  rw [zero_sub,zero_add] at r
  let U := Ioo (-ε) ε
  have u : U ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr p) p
  have time (t) (ht : t ∈ U) : HasDerivAt (fun z => (y z).1) 1 t := (r t ht).fst
  have z : EqOn (fun t => (y t).1) id U := by
    apply (convex_Ioo (-ε) ε).eqOn_of_fderivWithin_eq (𝕜:=ℝ)
      (fun t ht => (time t ht).differentiableAt.differentiableWithinAt)
      differentiableOn_id isOpen_Ioo.uniqueDiffOn _ (mem_of_mem_nhds u)
      (show (y 0).1 = id 0 by rw [h]; rfl)
    intro t ht
    exact ((time t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (isOpen_Ioo.uniqueDiffOn _ ht)).trans ((hasDerivAt_id t).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_Ioo.uniqueDiffOn _ ht)).symm
  let X := fun t => (y t).2.1
  let V := fun t => (y t).2.2
  have d : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt X (V t) t :=
    Eventually.mono u fun t ht => (r t ht).snd.fst
  have e : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt V (F (t,X t)) t := by
    filter_upwards [u] with t ht
    change HasDerivAt (fun t => (y t).2.2) (F (id t,(y t).2.1)) t
    rw [← z ht]
    exact (r t ht).snd.snd
  have v : ContDiffAt ℝ 0 V 0 :=
    contDiffAt_zero.mpr ⟨_,e,fun _ q => q.continuousAt.continuousWithinAt⟩
  have w : ContDiffAt ℝ 1 X 0 := gain (n:=0) d v
  have f : ContDiffAt ℝ 1 (fun t => F (t,X t)) 0 := by
    have a : ContDiffAt ℝ 1 F ((0:ℝ),X 0) := by
      rw [show X 0 = 0 by simp [X,h] ]
      exact c
    exact a.comp (f:=fun t => (t,X t)) 0 (contDiffAt_id.prodMk w)
  have l : ContDiffAt ℝ 3 X 0 := gain (n:=2) d (gain (n:=1) e f)
  obtain ⟨θ,b,i,q⟩ := time_window (l.eventually (by simp))
  have k : X ∘ θ =ᶠ[𝓝 (0:ℝ)] X := q.mono fun _ g => congrArg X g
  refine ⟨X ∘ θ,contDiff_iff_contDiffAt.mpr (fun t => (i t).comp t b.contDiffAt),
    k.self_of_nhds.trans (by simp [X,h]),k.deriv_eq.trans (d.self_of_nhds.deriv.trans
      (by simp [V,h])),?_⟩
  have i : deriv (X ∘ θ) =ᶠ[𝓝 (0:ℝ)] V :=
    (k.eventuallyEq_nhds.and d).mono fun _ h => h.1.deriv_eq.trans h.2.deriv
  filter_upwards [i.eventuallyEq_nhds,k,e] with t a b c
  rw [a.deriv_eq,b,c.deriv]

end Galerkin

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
