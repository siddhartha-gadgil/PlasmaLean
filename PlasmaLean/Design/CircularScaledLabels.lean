/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledIteration
public import PlasmaLean.Design.CircularScaledLimit

/-! # Identifying both generating labels with their analytic strip limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Orbit
variable {d : Budget} {H V : Ham} {m M ω : ℝ} {U : Domain H V m M}
  {b : ℕ → ℝ} (o : Orbit d U ω b)

include o

theorem specified_labels {X W : Label}
    (tx : ∀ z, Tendsto (fun n => o.X n z) atTop (𝓝 (X z)))
    (tw : ∀ z, Tendsto (fun n => o.W n z) atTop (𝓝 (W z)))
    {β : ℝ} (lim : Tendsto b atTop (𝓝 β)) :
    ∃ g : LabelGraph H V ω β, (∀ z, state g.X g.W z ∈ U.S) ∧ g.X = X ∧ g.W = W := by
  obtain ⟨X',cx,bd⟩ := o.cx.limit
  obtain ⟨W',cw,_⟩ := o.cw.limit
  have ex : X' = X := funext fun z => tendsto_nhds_unique (cx.point z) (tx z)
  have ew : W' = W := funext fun z => tendsto_nhds_unique (cw.point z) (tw z)
  subst X' W'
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
    fun z => (o.residual cx cw small z).1,rfl,rfl⟩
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

end Orbit

namespace Setup.Sequence
open Metric
variable {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω}
    {G : ℕ → Lift} (h : u.Sequence w G)
include h

theorem specified_graph {H V : Ham} {m M t : ℝ} {U : Domain H V m M}
    (seed : slice (u.seed t).X = Prod.fst)
    (ht : (t:ℂ) ∈ ball (0:ℂ) q.ρ) (comp : u.Compatible t U)
    {β : ℝ} (lim : Tendsto (fun i => (G i t).b.re) atTop (𝓝 β))
    {X W : Angular}
    (tx : ∀ z ∈ strip (q.s/2), Tendsto (fun n => (G n t).X z) atTop (𝓝 (X z)))
    (tw : ∀ z ∈ strip (q.s/2), Tendsto (fun n => (G n t).W z) atTop (𝓝 (W z))) :
    ∃ g : TiltGraph H V (1/2) 2 ω β, (∀ z, (z,g.mom z) ∈ U.S) ∧
      AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ ∧
      (∀ z, slice X (g.A z,z.2) = z.1) ∧ (∀ z, g.A (slice X z,z.2) = z.1) ∧
      ∀ z, g.F z = slice W (g.A z,z.2) := by
  have hs : 0 < q.s/2 := by linarith [q.run.init,q.run.pos 0,q.run.room 0]
  have mem (z : ℝ × ℝ) : ((z.1:ℂ),(z.2:ℂ)) ∈ strip (q.s/2) := by simp [strip,hs]
  have x (z) := Complex.continuous_re.continuousAt.tendsto.comp (tx _ (mem z))
  have y (z) := Complex.continuous_re.continuousAt.tendsto.comp (tw _ (mem z))
  obtain ⟨g,inside,ex,ew⟩ := (h.realOrbit seed ht comp).specified_labels
    (X := slice X) (W := slice W) x y lim
  obtain ⟨ax',aw'⟩ := h.analytic strip_analytic ht
  have anX : AnalyticOnNhd ℝ g.X univ := by rw [ex]; exact ax' _ x
  have anW : AnalyticOnNhd ℝ g.W univ := by rw [ew]; exact aw' _ y
  obtain ⟨A,ca,xa,ax⟩ := label_inverse g.cx g.small
  have anA := analytic_label_inverse anX ca xa ax
  refine ⟨g.graph A ca xa ax,?_,?_,anA,?_,?_,?_⟩
  · intro z
    rw [g.graph_mom]
    have hz := inside (A z,z.2)
    unfold state at hz
    rw [xa,Prod.mk.eta] at hz
    exact hz
  · intro z _
    exact (anW (A z,z.2) (mem_univ _)).comp (f := fun w => (A w,w.2)) ((anA z (mem_univ _)).prod analyticAt_snd)
  · rw [← ex]; exact xa
  · rw [← ex]; exact ax
  · rw [← ew]; intro z; rfl

end Setup.Sequence

end PlasmaLean.Circular.CoilControl.Newton
