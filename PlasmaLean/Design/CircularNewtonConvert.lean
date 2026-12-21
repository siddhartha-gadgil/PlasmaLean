/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonResidual

/-! # Global inversion of the limiting labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Orbit
variable {d : Budget} {H V : Ham} {m M ω : ℝ} {U : Domain H V m M}
  {b : ℕ → ℝ} (o : Orbit d U ω b)

include o

theorem labels {β : ℝ} (lim : Tendsto b atTop (𝓝 β)) :
    ∃ g : LabelGraph H V ω β, ∀ z, state g.X g.W z ∈ U.S := by
  obtain ⟨X,cx,bd⟩ := o.cx.limit
  obtain ⟨W,cw,_⟩ := o.cw.limit
  have small (z) : ‖fderiv ℝ X z - ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1/2 := by
    have hz := bd z
    rw [o.init,hasFDerivAt_fst.fderiv,dist_comm,dist_eq_norm] at hz
    exact hz
  let c := (W (0,2*π)-W (0,0))/(2*π)
  have tc : Tendsto o.c atTop (𝓝 c) := by
    have h := ((cw.point (0,2*π)).sub (cw.point (0,0))).div_const (2*π)
    apply h.congr'
    filter_upwards with n
    have eq := o.wu n 0 0
    rw [zero_add] at eq
    change (o.W n (0,2*π)-o.W n (0,0))/(2*π) = o.c n
    rw [eq,add_sub_cancel_left,mul_div_cancel_left₀ _ two_pi_pos.ne']
  refine ⟨⟨X,W,c,cx.smooth,cw.smooth,?_,?_,?_,?_,small,
    fun z => (o.residual cx cw small z).2.1,fun z => (o.residual cx cw small z).2.2⟩,
    fun z => (o.residual cx cw small z).1⟩
  · intro x y
    exact tendsto_nhds_unique (cx.point _) (((cx.point (x,y)).add_const (2*π)).congr'
      (Eventually.of_forall fun n => (o.xa n x y).symm))
  · intro x y
    exact tendsto_nhds_unique (cx.point _) ((cx.point (x,y)).congr'
      (Eventually.of_forall fun n => (o.xu n x y).symm))
  · intro x y
    exact tendsto_nhds_unique (cw.point _) (((cw.point (x,y)).add (lim.const_mul (2*π))).congr'
      (Eventually.of_forall fun n => (o.wa n x y).symm))
  · intro x y
    exact tendsto_nhds_unique (cw.point _) (((cw.point (x,y)).add (tc.const_mul (2*π))).congr'
      (Eventually.of_forall fun n => (o.wu n x y).symm))

theorem graph {β : ℝ} (lim : Tendsto b atTop (𝓝 β)) :
    ∃ g : TiltGraph H V (1/2) 2 ω β, ∀ z, (z,g.mom z) ∈ U.S := by
  obtain ⟨g,inside⟩ := o.labels lim
  obtain ⟨A,ca,xa,ax⟩ := label_inverse g.cx g.small
  refine ⟨g.graph A ca xa ax,?_⟩
  intro z
  rw [g.graph_mom]
  have hz := inside (A z,z.2)
  unfold state at hz
  rw [xa,Prod.mk.eta] at hz
  exact hz

end Orbit

end PlasmaLean.Circular.CoilControl.Newton
