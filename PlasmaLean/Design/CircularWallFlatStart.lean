/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRestartError
public import PlasmaLean.Design.CircularWallRealGraph

/-! # Translated and displaced flat launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory



variable {P : Angles → Angles} {α β b d M ε e J R r : ℝ}

theorem flat_translated
    (eq : ∀ z : ℂ, |z.im| < b → P (z,0) = (z+2*π*α,0))
    (per : Periods P (flatLaunch 0) (fun _ => 1)) (bd : 2*π*|β-α| ≤ d) :
    WallTrial P (flatLaunch 0) (flatLaunch 0) (((2*π*(β-α):ℝ):ℂ),0) (2*π*β) b d 0 := by
  have pd : 0 ≤ d := (by positivity : 0 ≤ 2*π*|β-α|).trans bd
  refine ⟨rfl,fun z _ => differentiableAt_id.prodMk (differentiableAt_const _),
    fun t => by simp [flatLaunch,RealPair],per,by simp [RealPair],?_,
    fun z _ => by simpa using pd,fun z _ => by simpa using pd,?_⟩
  · rw [Prod.norm_def,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos two_pi_pos,norm_zero]
    exact max_le bd pd
  · intro z hz
    rw [residual]
    simp only [flatLaunch,Complex.ofReal_zero,eq z hz,norm_le_zero_iff,sub_eq_zero]
    ext1 <;> simp
    ring

theorem CanonicalData.flat_start (h : CanonicalData P (flatLaunch 0) (2*π*α) b M ε e J R)
    (eq : ∀ z : ℂ, |z.im| < b → P (z,0) = (z+2*π*α,0))
    (hr : |r| ≤ R) (β : ℝ) :
    WallTrial P (flatLaunch r) (flatLaunch r) 0 (2*π*β) b 0
      ((M+J*R+1)*|r|+M*|2*π*β-2*π*α|) := by
  refine ⟨rfl,fun z _ => differentiableAt_id.prodMk (differentiableAt_const _),
    fun t => by simp [flatLaunch,RealPair],
    ⟨fun z => by simp [flatLaunch,Prod.mk_add_mk],h.periods.ret,h.periods.density⟩,
    by simp [RealPair],by simp,fun z _ => by simp,fun z _ => by simp,?_⟩
  have ex (z : ℂ) (hz : |z.im| < b) :
      P (flatLaunch 0 z)+(0 : Angles) = flatLaunch 0 (z+((2*π*α:ℝ):ℂ)) := by
    simp [flatLaunch,eq z hz]
  have ew : ‖((0,r):Angles)‖ = |r| := by simp [Prod.norm_def]
  intro z hz
  have l := h.restart_error ex (ew.le.trans hr) (2*π*β) z hz
  rw [ew,show (fun t => flatLaunch 0 t + ((0,r):Angles)) = flatLaunch r by
    funext t; simp [flatLaunch,Prod.mk_add_mk]] at l
  exact l

end PlasmaLean.Circular.Construction.Flow.RotationSeries
