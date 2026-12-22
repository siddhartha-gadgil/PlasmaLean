/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCanonicalExtension

/-! # Area preservation of an injective canonical return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries



open Persist Filter Topology

theorem real_preserve {S : Set Plane} {F : Plane → Plane} (op : IsOpen S)
    (af : AnalyticOnNhd ℝ F S) (inj : InjOn F S)
    (det : ∀ x ∈ S, (fderiv ℝ F x).det = 1) : Preserves S F (fun _ => 1) := by
  have loc (y) (hy : y ∈ F '' S) :
      F '' S ∈ 𝓝 y ∧ AnalyticAt ℝ (Function.invFunOn F S) y := by
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨g,a,h,k⟩ := inverse_chart (af x hx) (by rw [det x hx]; exact one_ne_zero)
    have m := op.mem_nhds hx
    rw [← h.self_of_nhds] at m
    constructor
    · filter_upwards [k,a.continuousAt.tendsto.eventually m] with z e mz
      exact ⟨g z,mz,e⟩
    · apply a.congr
      filter_upwards [k,a.continuousAt.tendsto.eventually m] with z e mz
      exact (inj.leftInvOn_invFunOn mz).symm.trans (congrArg _ e)
  exact ⟨fun _ => rfl,inj,isOpen_iff_mem_nhds.mpr (fun y hy => (loc y hy).1),
    fun y hy => (loc y hy).2,fun _ _ => ⟨analyticAt_const,one_pos⟩,
    fun x hx => by simp [det x hx]⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
