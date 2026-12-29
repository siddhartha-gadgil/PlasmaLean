/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCapacity

/-! # Changing pressure response uniformly over every lift of the normal trace -/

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


include u

theorem pressure_shift (c : ContDiff ℝ 1 X) (b : ContDiff ℝ 1 Y)
    (h : EqOn X Y (range (Forms.torusMap v.S v.w))) (V : Space → Space) (p γ : ℝ) (z : Plane) :
    let x := movedPoint Ψ o z
    pressureRate v.G X V p γ x = pressureRate v.G Y V p γ x -
      (‖v.G x‖^2 + p*γ)*(fieldDiv X x - fieldDiv Y x) := by
  dsimp only
  have e : ⟪v.G (Forms.torusMap v.S v.w z),movedNormal Ψ o z⟫ = 0 := by
    apply u.reg.tangent_perp o (congrFun u.last) z
    rw [v.trace₃]
    exact v.tangent₃ z
  rw [u.last,pressureRate,pressureRate,tangential_eq u c b h _ _ e,h (mem_range_self z)]
  ring

theorem load_shift (c : ContDiff ℝ 1 X) (b : ContDiff ℝ 1 Y)
    (h : EqOn X Y (range (Forms.torusMap v.S v.w))) (V : Space → Space) (p γ : ℝ) (z : Plane) :
    let x := movedPoint Ψ o z
    loadRate v.G X V p γ x (V x) = loadRate v.G Y V p γ x (V x) +
      ((‖v.G x‖^2 + p*γ)*(fieldDiv X x - fieldDiv Y x)) • V x := by
  dsimp only
  rw [loadRate,loadRate,pressure_shift u c b h V p γ z,sub_sub_eq_add_sub,
    add_sub_right_comm]
  generalize movedPoint Ψ o z = x
  have f (A : Matrix) (r t : ℝ) (z : Space) :
      (A + (r+t) • ContinuousLinearMap.id ℝ Space) z =
        (A + r • ContinuousLinearMap.id ℝ Space) z + t • z := by
    change A z + (r+t) • z = (A z + r • z) + t • z
    rw [_root_.add_smul,add_assoc]
  exact f _ _ _ _

theorem response_shift (c : ContDiff ℝ 1 X) (b : ContDiff ℝ 1 Y)
    (h : EqOn X Y (range (Forms.torusMap v.S v.w)))
    (a : ∀ z, let x := movedPoint Ψ o z
              fieldDiv X x - fieldDiv Y x = L * trace Ψ o Y z)
    (g : ContDiff ℝ 1 V) (k : trace Ψ o V = trace Ψ o Y) (γ : ℝ) :
    response Ψ o v X V μ p q γ = response Ψ o v Y V μ p q γ +
      L * ∫ y, leverage Ψ o v.G Y (μ*q*γ) y ∂cellMeasure := by
  have t : ∀ x ∈ range (Forms.torusMap v.S v.w),
      ContinuousAt (loadRate v.G Y V (μ*q) γ) x := by
    rw [← u.last]
    rintro _ ⟨y,rfl⟩
    exact continuous_load (field_smooth u y) b g _ _
  rw [response,response,add_assoc (_+_) (sheet _ _ _ _) (L * _)]
  congr 1
  rw [sheet,sheet,Outer.Affine.flux_rate u.reg,Outer.Affine.flux_rate u.reg,
    ← integral_const_mul,← integral_add (sheet_int u t g.continuous)
      ((leverage_int u b.continuous _).const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  have r : ⟪V (movedPoint Ψ o z),movedNormal Ψ o z⟫ = trace Ψ o Y z := congrFun k z
  dsimp only [areaRate,leverage]
  rw [load_shift u c b h V _ _ z,inner_add_left,real_inner_smul_left,a z,r]
  ring

theorem retune (c : ContDiff ℝ 2 Y) (L : ℝ)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω) :
    ∃ X, ContDiff ℝ 2 X ∧ HasCompactSupport X ∧
      tsupport X ⊆ Ω ∩ W ∩ (closure (core v.R v.z))ᶜ ∧
      EqOn X Y (range (Forms.torusMap v.S v.w)) ∧
      (∀ z, let x := movedPoint Ψ o z
            fieldDiv X x - fieldDiv Y x = L * trace Ψ o Y z) ∧
      ∀ V, ContDiff ℝ 1 V → trace Ψ o V = trace Ψ o Y → ∀ γ,
        response Ψ o v X V μ p q γ = response Ψ o v Y V μ p q γ +
          L * ∫ y, leverage Ψ o v.G Y (μ*q*γ) y ∂cellMeasure := by
  let B := fun z => (L * trace Ψ o Y z) • movedNormal Ψ o z
  have n : ContDiff ℝ 2 (movedNormal Ψ o) := (u.reg.normal_smooth o).of_le (by norm_num)
  have b : ContDiff ℝ 2 B :=
    (contDiff_const.mul ((c.comp ((u.reg.point_smooth o).of_le (by norm_num))).inner ℝ n)).smul n
  have s (y z : Plane) (e : o.toTestFace.map y = o.toTestFace.map z) : B y = B z := by
    dsimp only [B,trace,movedPoint]
    rw [e,movedNormal_descends Ψ o y z e]
  obtain ⟨X,k,r,l,j,d⟩ := realize_jet u c B b s a h
  have g (z) : fieldDiv X (movedPoint Ψ o z) - fieldDiv Y (movedPoint Ψ o z) =
      L * trace Ψ o Y z := by
    have e := normal_entry u (k.of_le (by norm_num)) (c.of_le (by norm_num)) j z
    dsimp only at e
    rw [← u.last,d,inner_add_left,real_inner_self_eq_norm_sq,u.reg.normal_unit,one_pow,
      one_smul,add_sub_cancel_left] at e
    rw [e]
    dsimp only [B]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,u.reg.normal_unit,one_pow,mul_one]
  exact ⟨X,k,r,l,j,g,fun _ => response_shift u (k.of_le (by norm_num)) (c.of_le (by norm_num)) j g⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
