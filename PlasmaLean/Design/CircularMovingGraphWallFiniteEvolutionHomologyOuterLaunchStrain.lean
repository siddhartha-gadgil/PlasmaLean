/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchRigid

/-! # Resolving the obstruction into the normal derivative of the normal velocity -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


/-- A map killing the two tangential directions has trace equal to its
normal-normal entry. -/
theorem transverse_trace {L : Matrix} {n : Space} (a : ‖n‖ = 1)
    (e : ∀ z, ⟪z,n⟫ = 0 → L z = 0) : divOp L = ⟪L n,n⟫ := by
  have r : L = InnerProductSpace.rankOne ℝ (L n) n := by
    ext1 z
    have k := e (z - ⟪n,z⟫ • n) (by
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,a,real_inner_comm]
      ring)
    rw [map_sub,map_smul,sub_eq_zero] at k
    rw [InnerProductSpace.rankOne_apply]
    exact k
  rw [← trace_eq_div,real_inner_comm]
  conv_lhs => rw [r]
  rw [TauCeti.traceCLM_apply,InnerProductSpace.rankOne_def]
  exact LinearMap.trace_smulRight (innerSL ℝ n).toLinearMap (L n)

include u

theorem tangential_eq (c : ContDiff ℝ 1 X) (b : ContDiff ℝ 1 V)
    (h : EqOn X V (range (Forms.torusMap v.S v.w))) (y : Plane)
    (z : Space) (e : ⟪z,movedNormal Ψ o y⟫ = 0) :
    fderiv ℝ X (Forms.torusMap v.S v.w y) z =
      fderiv ℝ V (Forms.torusMap v.S v.w y) z := by
  let T := Forms.torusMap v.S v.w
  obtain ⟨w,a⟩ := tangent_of_normal_zero (v.dom.outer.immersion y) (u.reg.normal_unit o y)
    (fun z => u.reg.tangent_perp o (congrFun u.last) y ⟨z,rfl⟩) e
  have s := v.dom.outer.contDiff_torusMap.differentiable (by norm_num) y
  have f : X ∘ T = V ∘ T := funext fun _ => h (mem_range_self _)
  have j := fderiv_comp y (c.differentiable one_ne_zero (T y)) s
  rw [show T = Forms.torusMap v.S v.w from rfl] at f
  rw [f,fderiv_comp y (b.differentiable one_ne_zero _) s] at j
  rw [← a]
  exact congrArg (fun L : Plane →L[ℝ] Space => L w) j.symm

theorem normal_entry (c : ContDiff ℝ 1 X) (b : ContDiff ℝ 1 V)
    (h : EqOn X V (range (Forms.torusMap v.S v.w))) (y : Plane) :
    let x := Forms.torusMap v.S v.w y
    let n := movedNormal Ψ o y
    fieldDiv X x - fieldDiv V x = ⟪fderiv ℝ X x n,n⟫ - ⟪fderiv ℝ V x n,n⟫ := by
  dsimp only
  rw [fieldDiv,fieldDiv,← trace_eq_div,← trace_eq_div,← map_sub,
    trace_eq_div,← inner_sub_left]
  exact transverse_trace (L:= fderiv ℝ X (Forms.torusMap v.S v.w y) - fderiv ℝ V (Forms.torusMap v.S v.w y))
    (u.reg.normal_unit o y) (fun z e =>
    sub_eq_zero.mpr (tangential_eq u c b h y z e))

theorem normal_strain (c : ContDiff ℝ 1 X)
    (h : EqOn X (Outer.Affine.change d) (range (Forms.torusMap v.S v.w))) (y : Plane) :
    let x := Forms.torusMap v.S v.w y
    let n := movedNormal Ψ o y
    fieldDiv X x - 3*d.1 = ⟪fderiv ℝ X x n,n⟫ - d.1 := by
  dsimp only
  rw [← affine_div d (Forms.torusMap v.S v.w y),
    normal_entry u c ((Outer.Affine.smooth d).of_le (by norm_num)) h y,affine_deriv,
    show (d.1 • ContinuousLinearMap.id ℝ Space) (movedNormal Ψ o y) = d.1 • movedNormal Ψ o y from rfl,
    real_inner_smul_left,
    real_inner_self_eq_norm_sq,u.reg.normal_unit o y,one_pow,mul_one]

theorem normal_strain_positive (pm : 0 ≤ μ) (pq : q ≤ p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
    (n : I.Nontrivial)
    (h : EqOn (Material.velocity m.shell 0) (Outer.Affine.change d)
      (range (Forms.torusMap v.S v.w))) (nd : d ≠ 0) :
    ∃ y, let x := Forms.torusMap v.S v.w y
         let N := movedNormal Ψ o y
         let X := Material.velocity m.shell 0
         0 < (⟪fderiv ℝ X x N,N⟫ - d.1) * ⟪X x,N⟫ := by
  have c : ContDiff ℝ 1 (Material.velocity m.shell 0) :=
    (smooth_velocity w.motion.shell).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨y,r⟩ := transverse_positive u pm pq w hn z n h nd p₀
  refine ⟨y,?_⟩
  dsimp only at r ⊢
  rw [normal_strain u c h y] at r
  exact r

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
