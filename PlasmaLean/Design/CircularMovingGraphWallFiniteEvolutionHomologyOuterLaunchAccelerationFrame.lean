/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationSurface

/-! # Normal acceleration inequalities for all changes of scale and position -/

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


def secondChange (f : ℝ → ℝ × Space) := Slip.direction (Slip.direction f) 0

theorem frame_zero (j : ∀ t, 0 < 1+(f t).1) (z : f 0 = 0) :
    frame f j 0 = Homeomorph.refl _ := by
  ext1 y
  change Outer.Affine.move (f 0) y = y
  simp [Outer.Affine.move,z]

theorem frame_rate (c : ContDiff ℝ 2 f) (j : ∀ t, 0 < 1+(f t).1) (t : ℝ) (x : Space) :
    Material.velocity (frame f j) t x = Outer.Affine.change (Slip.direction f t) x := by
  have b := frame_velocity c j t x
  rwa [spatialVelocity,Function.comp_apply,Homeomorph.symm_apply_apply] at b

theorem frame_acceleration (c : ContDiff ℝ 2 f) (j : ∀ t, 0 < 1+(f t).1) (x : Space) :
    acceleration (frame f j) 0 x = Outer.Affine.change (secondChange f) x := by
  have b : ContDiff ℝ 1 (Slip.direction f) :=
    ((contDiff_succ_iff_deriv (n:=1)).mp c.fst).2.2.prodMk
      ((contDiff_succ_iff_deriv (n:=1)).mp c.snd).2.2
  have i := (b.fst.differentiable (by norm_num) 0).hasDerivAt
  have y := (b.snd.differentiable (by norm_num) 0).hasDerivAt
  have e : HasDerivAt (fun t => Material.velocity (frame f j) t x)
      (Outer.Affine.change (secondChange f) x) 0 := by
    simp_rw [frame_rate c j]
    exact (i.smul_const x).add y
  exact e.deriv

theorem change_germ {g : ℝ → ℝ × Space} (e : f =ᶠ[𝓝 (0:ℝ)] g) :
    Slip.direction f =ᶠ[𝓝 (0:ℝ)] Slip.direction g := by
  filter_upwards [eventually_eventually_nhds.mpr e] with t ht
  change f =ᶠ[𝓝 t] g at ht
  exact Prod.ext ((ht.fun_comp Prod.fst).deriv_eq) ((ht.fun_comp Prod.snd).deriv_eq)

theorem frame_germ (c : ContDiffAt ℝ 2 f 0) (z : f 0 = 0)
    (g : ∀ᶠ t in 𝓝[>] (0:ℝ), Shape v m t (f t)) :
    ∃ h : ℝ → ℝ × Space, ContDiff ℝ 2 h ∧ h 0 = 0 ∧ (∀ t, 0 < 1+(h t).1) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), Shape v m t (h t)) ∧
      Slip.direction h 0 = Slip.direction f 0 ∧ secondChange h = secondChange f := by
  obtain ⟨h,a,b,e⟩ := Slip.extend (f:=f) (isCompact_singleton (x:=(0:ℝ))) (by
    rintro t (rfl : t = 0)
    exact ⟨c,by simp [z]⟩)
  have i := e 0 (mem_singleton _)
  refine ⟨h,a,i.self_of_nhds.trans z,b,?_,(change_germ i).self_of_nhds,
    (change_germ (change_germ i)).self_of_nhds⟩
  filter_upwards [g,i.filter_mono nhdsWithin_le_nhds] with t ht j
  rwa [j]

include u in
theorem affine_plane (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : ContDiffAt ℝ 2 f 0) (z : f 0 = 0)
    (g : ∀ᶠ t in 𝓝[>] (0:ℝ), Shape v m t (f t))
    (hx : x ∈ frontier (core v.S v.w)) {n : Space}
    (s : ∀ y ∈ frontier (core v.S v.w), ⟪n,y - x⟫ ≤ 0) :
    0 ≤ ⟪n,Outer.Affine.change (secondChange f) x⟫ := by
  obtain ⟨b,d,l,j,e,_,k⟩ := frame_germ c z g
  rw [← k,← frame_acceleration d j]
  apply plane_test u a h r hm (frame_regular d j) (frame_zero j l) e hx s
  exact Eventually.of_forall (fun t y hy => by
    change ⟪n,Outer.Affine.move (b t) y - Outer.Affine.move (b t) x⟫ ≤ 0
    rw [Outer.Affine.move,Outer.Affine.move,add_sub_add_right_eq_sub,← smul_sub,real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (j t).le (s y hy))

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
