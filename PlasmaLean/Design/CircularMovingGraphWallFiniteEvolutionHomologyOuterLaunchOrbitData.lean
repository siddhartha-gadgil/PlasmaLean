/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCurvatureSurface

/-! # Affine one-parameter groups and observed surface supports -/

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


/-- One-parameter affine kinematics. In particular all continuous
rigid groups with twice differentiable orbits satisfy this condition. -/
structure AffineGroup (R : ℝ → Space ≃ₜ Space) : Prop where
  regular : Regular R
  zero : R 0 = Homeomorph.refl _
  product : ∀ s t x, R s (R t x) = R (s+t) x
  affine : ∀ s n, ∃ m : Space, ∀ x, ⟪n,R s x⟫ = ⟪m,x⟫ + ⟪n,R s 0⟫

theorem rigid_projection {P : Space ≃ₜ Space} (h : Isometry P) (n : Space) :
    ∃ m : Space, ∀ x, ⟪n,P x⟫ = ⟪m,x⟫ + ⟪n,P 0⟫ := by
  let m := P.symm (n + P 0)
  have e : P m = n + P 0 := P.apply_symm_apply _
  have b := h.dist_eq m 0
  rw [dist_eq_norm,dist_zero_right,e,add_sub_cancel_right] at b
  refine ⟨m,fun x => ?_⟩
  have a := h.dist_eq x 0
  have d := h.dist_eq m x
  rw [dist_eq_norm,dist_zero_right] at a
  rw [dist_eq_norm,dist_eq_norm,e,show n + P 0 - P x = n - (P x - P 0) by abel] at d
  have i := congrArg (fun y : ℝ => y^2) d
  rw [norm_sub_sq_real,norm_sub_sq_real m x,a,b,inner_sub_right] at i
  linarith only [i]

theorem affine_rigid (c : Regular R) (z : R 0 = Homeomorph.refl _)
    (e : ∀ s t x, R s (R t x) = R (s+t) x)
    (b : ∀ s, Isometry (R s)) : AffineGroup R :=
  ⟨c,z,e,fun s => rigid_projection (b s)⟩

def altitude (D : Set Space) (R : ℝ → Space ≃ₜ Space) (n : Space) (s : ℝ) :=
  sSup ((fun x => ⟪n,R s x⟫) '' D)

theorem altitude_max (k : IsCompact D) (i : D.Nonempty)
    (R : ℝ → Space ≃ₜ Space) (n : Space) (s : ℝ) :
    ∃ x ∈ D, altitude D R n s = ⟪n,R s x⟫ := by
  obtain ⟨x,hx,e⟩ := k.exists_isMaxOn i (continuous_const.inner (𝕜:=ℝ)
    (f:=fun _ => n) (R s).continuous).continuousOn
  refine ⟨x,hx,IsGreatest.csSup_eq ⟨mem_image_of_mem _ hx,?_⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact e hy

theorem altitude_le (k : IsCompact D) (i : D.Nonempty) (n : Space) {b : ℝ}
    (h : ∀ x ∈ D, ⟪n,R s x⟫ ≤ b) : altitude D R n s ≤ b := by
  obtain ⟨x,hx,e⟩ := altitude_max k i R n s
  exact e.trans_le (h x hx)

theorem le_altitude (k : IsCompact D) (hx : x ∈ D)
    (R : ℝ → Space ≃ₜ Space) (n : Space) (s : ℝ) : ⟪n,R s x⟫ ≤ altitude D R n s :=
  le_csSup (k.bddAbove_image (continuous_const.inner (R s).continuous).continuousOn)
    (mem_image_of_mem _ hx)

theorem compact_face (u : WallData v H μ p q b i o U J D W Ψ C) :
    IsCompact (frontier (core v.S v.w)) ∧ (frontier (core v.S v.w)).Nonempty := by
  rw [← Faces.last u]
  exact ⟨v.dom.outer.periodicTorus.isCompact_range_torusMap,range_nonempty _⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
