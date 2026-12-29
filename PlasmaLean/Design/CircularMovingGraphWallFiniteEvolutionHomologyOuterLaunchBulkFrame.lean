/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkReduce

/-! # Only the surface value and scalar Jacobian matter for finite matching -/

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


def materialDensity (Ψ : Space ≃ₜ Space) (o : CurvedFace)
    (Q : ℝ → Space ≃ₜ Space) (t : ℝ) (y : Plane) :=
  (Material.J Q t (movedPoint Ψ o y))⁻¹

def relativeColumn (Ψ : Space ≃ₜ Space) (o : CurvedFace) (R Q : ℝ → Space ≃ₜ Space)
    (t : ℝ) (y : Plane) :=
  let x := movedPoint Ψ o y
  (Material.F R t x).inverse ((Material.F Q t x - Material.F R t x) (movedNormal Ψ o y))

include u

theorem rank_one (a : SmoothClock W R) (b : CollarMotion (shellCollar u Ω) W Q)
    (h : ∀ y, Q t (movedPoint Ψ o y) = R t (movedPoint Ψ o y)) (y : Plane) :
    Material.F Q t (movedPoint Ψ o y) = Material.F R t (movedPoint Ψ o y) +
      InnerProductSpace.rankOne ℝ ((Material.F Q t (movedPoint Ψ o y) -
        Material.F R t (movedPoint Ψ o y)) (movedNormal Ψ o y)) (movedNormal Ψ o y) := by
  let n := movedNormal Ψ o y
  let x := movedPoint Ψ o y
  have k : EqOn (Q t) (R t) (range (Forms.torusMap v.S v.w)) := by
    rw [← u.last]
    rintro _ ⟨z,rfl⟩
    exact h z
  have f := tangential_eq u ((b.chart t).smooth.of_le (by norm_num))
    ((a.smooth_at t).of_le (by norm_num)) k y
  rw [← u.last] at f
  let L := Material.F Q t x - Material.F R t x
  have g : L = InnerProductSpace.rankOne ℝ (L n) n := by
    ext1 z
    have l : L (z - ⟪n,z⟫ • n) = 0 := by
      apply sub_eq_zero.mpr
      apply f
      change ⟪z - ⟪n,z⟫ • n,n⟫ = 0
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
        show ‖n‖ = 1 from u.reg.normal_unit _ _,real_inner_comm]
      ring
    rw [map_sub,map_smul,sub_eq_zero] at l
    rw [InnerProductSpace.rankOne_apply]
    exact l
  rw [add_comm]
  exact (sub_eq_iff_eq_add.mp g)

theorem determine_frame (a : SmoothClock W R) (b : CollarMotion (shellCollar u Ω) W Q)
    (h : ∀ y, Q t (movedPoint Ψ o y) = R t (movedPoint Ψ o y))
    (e : materialDensity Ψ o Q t = d t) (y : Plane) :
    Material.F Q t (movedPoint Ψ o y) = Material.F R t (movedPoint Ψ o y) +
      InnerProductSpace.rankOne ℝ
        (columnChange Ψ o R d (relativeColumn Ψ o R Q) t y) (movedNormal Ψ o y) := by
  let x := movedPoint Ψ o y
  let n := movedNormal Ψ o y
  let v := (Material.F Q t x - Material.F R t x) n
  have i := invertible (a.pos t x)
  have j : Material.J Q t x = Material.J R t x * (1 + ⟪n,(Material.F R t x).inverse v⟫) :=
    (congrArg (fun L : Matrix => L.det) (rank_one u a b h y)).trans (updated_det _ _ _ i)
  have g : (d t y)⁻¹ / Material.J R t x - 1 =
      ⟪relativeColumn Ψ o R Q t y,movedNormal Ψ o y⟫ := by
    rw [← e,materialDensity,inv_inv,j,mul_div_cancel_left₀ _ (a.pos t x).ne',
      add_sub_cancel_left,real_inner_comm]
    rfl
  have m : columnChange Ψ o R d (relativeColumn Ψ o R Q) t y = v := by
    rw [columnChange,fillNormal,g,sub_self,zero_smul,add_zero]
    exact i.self_apply_inverse v
  rw [m]
  exact rank_one u a b h y

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
