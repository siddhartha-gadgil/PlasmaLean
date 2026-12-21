/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerInverse
public import PlasmaLean.Design.CircularPowerPeriodic

/-! # Analyticity of the real graph obtained from the complex iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Orbit
variable {d : Budget} {H V : Ham} {m M ω : ℝ} {U : Domain H V m M}
  {b : ℕ → ℝ} (o : Orbit d U ω b)

include o

theorem analytic_labels
    (anX : ∀ X : Label, (∀ z, Tendsto (fun n => o.X n z) atTop (𝓝 (X z))) →
      AnalyticOnNhd ℝ X univ)
    (anW : ∀ W : Label, (∀ z, Tendsto (fun n => o.W n z) atTop (𝓝 (W z))) →
      AnalyticOnNhd ℝ W univ) {β : ℝ} (lim : Tendsto b atTop (𝓝 β)) :
    ∃ g : LabelGraph H V ω β, (∀ z, state g.X g.W z ∈ U.S) ∧
      AnalyticOnNhd ℝ g.X univ ∧ AnalyticOnNhd ℝ g.W univ := by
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
    fun z => (o.residual cx cw small z).1,anX X cx.point,anW W cw.point⟩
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

def realOrbit {H V : Ham} {m M t : ℝ} {U : Domain H V m M}
    (seed : slice (u.seed t).X = Prod.fst)
    (ht : (t:ℂ) ∈ ball (0:ℂ) q.ρ) (comp : u.Compatible t U) :
    Orbit q.run.budget U ω (fun i => (G i t).b.re) := by
  obtain ⟨cx,cw⟩ := corrections h.st h.up ht
  have sm (i) := (h.st i).smooth.smooth t ht
  have bd (i) := (h.st i).restrict ht comp
  refine ⟨fun i => slice (G i t).X,fun i => slice (G i t).W,fun i => (G i t).c.re,
    by rw [h.init]; exact seed,cx,cw,?_,?_,?_,?_,fun i z => (bd i z).1,
    fun i z => (bd i z).2.1,fun i z => (bd i z).2.2⟩
  · intro i x y
    simpa [slice] using congrArg Complex.re ((sm i).xa x y)
  · intro i x y
    simpa [slice] using congrArg Complex.re ((sm i).xu x y)
  · intro i x y
    simpa [slice,Complex.mul_re] using congrArg Complex.re ((sm i).wa x y)
  · intro i x y
    simpa [slice,Complex.mul_re] using congrArg Complex.re ((sm i).wu x y)

theorem analytic_graph {H V : Ham} {m M t : ℝ} {U : Domain H V m M}
    (ana : ∀ {s A : ℝ} {f : Angular}, 0 < s → 0 ≤ A → StripFunction s A f →
      AnalyticOnNhd ℂ f (strip s))
    (seed : slice (u.seed t).X = Prod.fst)
    (ht : (t:ℂ) ∈ ball (0:ℂ) q.ρ) (comp : u.Compatible t U)
    {β : ℝ} (lim : Tendsto (fun i => (G i t).b.re) atTop (𝓝 β)) :
    ∃ g : TiltGraph H V (1/2) 2 ω β, (∀ z, (z,g.mom z) ∈ U.S) ∧
      AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ := by
  obtain ⟨x,y⟩ := h.analytic ana ht
  obtain ⟨g,inside,anX,anW⟩ := (h.realOrbit seed ht comp).analytic_labels x y lim
  obtain ⟨A,ca,xa,ax⟩ := label_inverse g.cx g.small
  have anA := analytic_label_inverse anX ca xa ax
  refine ⟨g.graph A ca xa ax,?_,?_,anA⟩
  · intro z
    rw [g.graph_mom]
    have hz := inside (A z,z.2)
    unfold state at hz
    rw [xa,Prod.mk.eta] at hz
    exact hz
  · intro z _
    exact (anW (A z,z.2) (mem_univ _)).comp (f := fun w => (A w,w.2)) ((anA z (mem_univ _)).prod analyticAt_snd)

end Setup.Sequence

end PlasmaLean.Circular.CoilControl.Newton
