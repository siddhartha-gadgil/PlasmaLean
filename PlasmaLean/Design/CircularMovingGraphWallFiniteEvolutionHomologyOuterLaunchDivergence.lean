/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchExcess

/-! # A nonzero affine launch requires a signed excess in transverse strain -/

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


theorem defect_div (k : ContDiff ℝ 1 X)
    (e : EqOn X (Outer.Affine.change d) (range (Forms.torusMap v.S v.w)))
    (x : Space) (hx : x ∈ range (Forms.torusMap v.S v.w)) (p γ : ℝ) :
    defect v.G X d p γ x = (‖v.G x‖^2 + p*γ)*(fieldDiv X x - 3*d.1) := by
  obtain ⟨y,rfl⟩ := hx
  let T := Forms.torusMap v.S v.w
  have h : v.G (T y) ∈ range (fderiv ℝ T y) := by
    rw [v.trace₃]
    exact v.tangent₃ y
  obtain ⟨w,b⟩ := h
  have s := v.dom.outer.contDiff_torusMap.differentiable (by norm_num) y
  have f : X ∘ T = Outer.Affine.change d ∘ T := funext fun _ => e (mem_range_self _)
  have j := fderiv_comp y (k.differentiable one_ne_zero (T y)) s
  rw [show T = Forms.torusMap v.S v.w from rfl] at f
  rw [f,fderiv_comp y ((Outer.Affine.smooth d).differentiable (by norm_num) _) s,affine_deriv] at j
  have i : fderiv ℝ X (T y) (v.G (T y)) = d.1 • v.G (T y) := by
    rw [← b]
    exact congrArg (fun L : Plane →L[ℝ] Space => L w) j.symm
  rw [defect,pressureRate,e (mem_range_self y),sub_self,map_zero,add_zero,i,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

include u

theorem normal_of_trace (e : EqOn (Material.velocity m.shell 0) (Outer.Affine.change d)
    (range (Forms.torusMap v.S v.w))) : Normal Ψ o m.shell (Outer.Affine.change d) := by
  intro y
  dsimp only
  rw [u.last,e (mem_range_self y),sub_self,inner_zero_left]

variable (pm : 0 ≤ μ) (pq : q ≤ p) (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
    (h : EqOn (Material.velocity m.shell 0) (Outer.Affine.change d)
      (range (Forms.torusMap v.S v.w))) (nd : d ≠ 0)
include pm pq w hn z n h nd

theorem transverse :
    cost Ψ o d + 9*d.1^2*(μ*q)*γ*volume.real (core v.S v.w) ≤
      ∫ y, let x := movedPoint Ψ o y
           (‖v.G x‖^2+μ*q*γ)*(fieldDiv (Material.velocity m.shell 0) x - 3*d.1) *
             areaRate Ψ o (Outer.Affine.change d) y ∂cellMeasure := by
  have c : ContDiff ℝ 1 (Material.velocity m.shell 0) :=
    (smooth_velocity w.motion.shell).comp (contDiff_const.prodMk contDiff_id)
  refine (excess u pm pq w hn z n (normal_of_trace u h) nd).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with y
  dsimp only
  rw [u.last,defect_div c h _ (mem_range_self y)]

theorem transverse_positive (p₀ : 0 ≤ q) :
    ∃ y, let x := Forms.torusMap v.S v.w y
         0 < (fieldDiv (Material.velocity m.shell 0) x - 3*d.1) *
           ⟪Material.velocity m.shell 0 x,movedNormal Ψ o y⟫ := by
  obtain ⟨y,a⟩ := defect_positive u pm pq w hn z n (normal_of_trace u h) nd p₀
  have c : ContDiff ℝ 1 (Material.velocity m.shell 0) :=
    (smooth_velocity w.motion.shell).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨y,?_⟩
  dsimp only at a ⊢
  rw [h (mem_range_self y)]
  rw [defect_div c h _ (mem_range_self y),mul_assoc] at a
  have g := zero_le_one.trans w.adiabatic.le
  exact pos_of_mul_pos_right a (by positivity)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
