/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMomentum
public import PlasmaLean.Design.CircularMovingMismatch
public import PlasmaLean.Design.CircularMovingColumn

/-! # Angular separation at a selected relative period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

open JetData

namespace Setup
variable {q : Plan} {u : Setup q} {m M D A B J Q K f s x β : ℝ}
  {w : Allowed q f} {t : ℂ → ℂ} {Q₀ : Angular} {S : GaugeSurface m M}

theorem SeedBounds.real_velocity (e : u.SeedBounds f D A B J K Q t Q₀)
    (hs : (s:ℂ) ∈ ball (0:ℂ) q.ρ) (comp : u.Compatible s S.U)
    (drift : t s = (x:ℂ)-f) (z : ℝ × ℝ) :
    (z,0) ∈ S.U.S ∧ |S.V z 0-x| ≤ B*D^2 := by
  have ps : 0 < q.s := by linarith [q.run.init,q.run.pos 0,q.run.room 0]
  have hz : embedPoint z ∈ strip q.s := by simp [embedPoint,strip,ps]
  have a := comp z (z.1,0,1,0,0) (by rw [e.state _ hs _ hz,embedPoint,dist_self]; exact (half_pos q.hr).le)
    (by simp) rfl (by simp) rfl rfl
  simp only [zero_div,Complex.zero_re,Complex.ofReal_re,Prod.mk.eta] at a
  have b := e.velocity _ hs _ hz
  rw [drift,sub_sub_sub_cancel_right] at b
  have h := (Complex.abs_re_le_norm _).trans b
  rw [Complex.sub_re,Complex.ofReal_re] at h
  exact ⟨a.1,by rw [← a.2.2]; exact h⟩

def Separated (S : GaugeSurface m M) (f x β : ℝ) :=
  ∃ g : TiltGraph S.H S.V (1/2) 2 f (-β), (∀ z, (z,g.mom z) ∈ S.U.S) ∧
    AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ ∧
    ∀ z, fderiv ℝ g.A z (x,1) ≠ f

theorem SeedBounds.separated (e : u.SeedBounds f D A B J K Q t Q₀)
    (pm : 0 < m) (pM : 0 < M) (hs : (s:ℂ) ∈ ball (0:ℂ) q.ρ)
    (comp : u.Compatible s S.U) (drift : t s = (x:ℂ)-f)
    (seed : u.seed = flatLift) (init : u.Initial f) (prep : u.Prepared w)
    (per : S.period f = -β)
    (margin : 2*((w.atStep 0).slope (A+A) * D^2 + 2*q.run.budget.tailFactor*q.e^2) ≤ |β|)
    (gap : B*D^2 < m*(|β|/3)) : Separated S f x β := by
  obtain ⟨G,i,st,up⟩ := iterate init prep
  have h : u.Sequence w G := ⟨i,st,up⟩
  obtain ⟨F,_,lim⟩ := h.period_limit (b := 0) (by rw [seed]; exact fun _ _ => rfl)
  have l := (lim _ hs).2
  have initX : slice (u.seed s).X = Prod.fst := by rw [seed]; funext z; exact Complex.ofReal_re z.1
  obtain ⟨g,ins,_⟩ := h.analytic_graph strip_analytic initX hs comp
    (Complex.continuous_re.continuousAt.tendsto.comp l)
  have eq := (S.period_eq pm pM (f := f) (b := (F s).re) ⟨g,ins⟩).symm.trans per
  obtain ⟨k,inside,af,aa,lower⟩ := h.momentum_graph seed hs comp l
    (h.first_column seed (e.firstBounds w) hs) (by rwa [eq,abs_neg])
  have vel := e.real_velocity hs comp drift
  have sep := moving_mismatch k S.U pm (fun z => (vel z).1) inside (fun z => (vel z).2) gap
    (by rw [← show |(F s).re| = |β| by rw [eq,abs_neg] ]; exact lower)
  unfold Separated
  rw [← eq]
  exact ⟨k,inside,af,aa,sep⟩

end Setup
end PlasmaLean.Circular.CoilControl.Newton
