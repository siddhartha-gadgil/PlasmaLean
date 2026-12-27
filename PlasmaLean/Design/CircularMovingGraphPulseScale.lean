/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilTransform
public import PlasmaLean.Design.CircularThermalExit
public import PlasmaLean.Design.ShapedWallSheet

/-! # Homogeneous scaling of finite windings and weak stress balance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric


open Stress CoilControl Liouville
open scoped RealInnerProductSpace

theorem scale_equilibrium {U : Set Space} {μ : ℝ} {p : Space → ℝ} {B : Space → Space}
    (h : Equilibrium U μ p B) (L : ℝ) : Equilibrium U μ ((L^2) • p) (L • B) := by
  have weak {F : Space → Space} (hf : WeakSolenoidal U F) (t : ℝ) :
      WeakSolenoidal U (t • F) := by
    intro ψ a b c
    obtain ⟨int,zero⟩ := hf ψ a b c
    simp only [Pi.smul_apply,map_smul,integral_smul,zero,smul_zero,and_true]
    exact int.smul t
  refine ⟨weak h.1 L,fun v => ?_⟩
  have e : (fun x => Stress.row μ ((L^2 • p) x) v ((L • B) x)) =
      L^2 • (fun x => Stress.row μ (p x) v (B x)) := by
    funext x
    simp only [Pi.smul_apply,Stress.row,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_right,smul_eq_mul,smul_sub,smul_smul]
    congr 2 <;> ring
  rw [e]
  exact weak (h.2 v) _

theorem scale_amplitudes {N : ℕ} (m : Fin N → Mount) (ρ L : ℝ) (b : Fin N → ℝ) :
    totalCurrent m ρ (L • b) = L • totalCurrent m ρ b := by
  funext x
  simp only [totalCurrent,Pi.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Mount.volumeCurrent,Mount.current,Mount.density,smul_eq_mul]
  split
  · rw [smul_smul]
    congr 1
    ring
  · rw [smul_zero]

theorem scale_volume (μ L : ℝ) (J : Space → Space) :
    volumeField μ (L • J) = L • volumeField μ J := by
  funext x
  have eq (y : Space) : currentKernel x y (L • J y) = L • currentKernel x y (J y) := by
    have cr : cross (L • J y) (x-y) = L • cross (J y) (x-y) := by
      simp [cross,map_smul]
    rw [currentKernel,currentKernel,cr,smul_comm]
  simp only [volumeField,Pi.smul_apply]
  simp_rw [eq,integral_smul]
  rw [smul_comm]

end Persist
end PlasmaLean.Circular.Construction.Flow
