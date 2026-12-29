/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationObserved

/-! # Quantitative bound on tangential slip at supporting spheres -/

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
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


variable {c₀ : Space}

theorem sphere_cap {x y : Space} (l : ‖y-c₀‖ ≤ ‖x-c₀‖) : cap (x-c₀) (1/2) x y ≤ 0 := by
  have j := pow_le_pow_left₀ (norm_nonneg _) l 2
  rw [show y-c₀ = x-c₀+(y-x) by abel,norm_add_sq_real] at j
  unfold cap
  linarith only [j]

theorem sphere_plane {x y : Space} (l : ‖y-c₀‖ ≤ ‖x-c₀‖) : ⟪x-c₀,y-x⟫ ≤ 0 :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ (1/2:ℝ) * ‖y-x‖^2)).trans (sphere_cap l)

theorem scale_cap (d : ℝ × Space) (x y n : Space) :
    cap ((1+d.1) • n) (1/2) (Outer.Affine.move d x) (Outer.Affine.move d y) =
      (1+d.1)^2 * cap n (1/2) x y := by
  simp only [cap,Outer.Affine.move,add_sub_add_right_eq_sub,← smul_sub,real_inner_smul_left,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

include u

theorem affine_sphere (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : ContDiffAt ℝ 2 f 0) (z : f 0 = 0)
    (g : ∀ᶠ t in 𝓝[>] (0:ℝ), Shape v m t (f t))
    (hx : x ∈ frontier (core v.S v.w))
    (s : ∀ y ∈ frontier (core v.S v.w), ‖y-c₀‖ ≤ ‖x-c₀‖) :
    ‖Material.velocity m.shell 0 x - Outer.Affine.change (Slip.direction f 0) x‖^2 ≤
      ⟪x-c₀,Outer.Affine.change (secondChange f) x⟫ := by
  obtain ⟨b,d,l,j,e,i,k⟩ := frame_germ c z g
  let n := fun t => (1+(b t).1) • (x-c₀)
  let n' := fun t => Outer.Affine.speed b t • (x-c₀)
  have n₀ : n 0 = x-c₀ := by simp [n,l]
  have m₀ (t) : HasDerivAt n (n' t) t :=
    (((d.fst.differentiable (by norm_num) t).hasDerivAt).const_add 1).smul_const _
  have c₁ : ContDiff ℝ 1 (Outer.Affine.speed b) :=
    ((contDiff_succ_iff_deriv (n:=1)).mp d.fst).2.2
  have m₁ : HasDerivAt n' (deriv (Outer.Affine.speed b) 0 • (x-c₀)) 0 :=
    ((c₁.differentiable (by norm_num) 0).hasDerivAt).smul_const _
  have q := cap_test u a h r hm (frame_regular d j) (frame_zero j l) e hx
    (κ:=1/2) m₀ m₁ (by rw [n₀]; exact fun y hy => sphere_plane (s y hy)) (by
      exact Eventually.of_forall (fun t y hy =>
        (scale_cap (b t) x y (x-c₀)).trans_le
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sphere_cap (s y hy)))))
  obtain ⟨v,w⟩ := q
  rw [n₀] at v
  unfold n' at w
  rw [n₀,real_inner_smul_left,v,mul_zero,mul_zero,zero_add,
    frame_rate d j,i,frame_acceleration d j,k] at w
  simpa using w

theorem affine_no_slip (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : ContDiffAt ℝ 2 f 0) (z : f 0 = 0)
    (g : ∀ᶠ t in 𝓝[>] (0:ℝ), Shape v m t (f t))
    (b : (secondChange f).1 ≤ 0)
    (hx : x ∈ frontier (core v.S v.w))
    (s : ∀ y ∈ frontier (core v.S v.w), ‖y-c₀‖ ≤ ‖x-c₀‖) :
    Material.velocity m.shell 0 x = Outer.Affine.change (Slip.direction f 0) x := by
  have w := affine_sphere u a h r hm c z g hx s
  rw [(affine_cone u a h r hm c z g).zero b] at w
  simpa [Outer.Affine.change,sub_eq_zero] using w

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
