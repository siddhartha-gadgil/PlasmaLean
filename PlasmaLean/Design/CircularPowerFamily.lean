/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerGraph

/-! # Selecting a real analytic graph with vanishing poloidal period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric
namespace Setup
variable {q : Plan} {H V : ℝ → Ham} {R m M : ℝ} {u : Setup q}

theorem LocalFamily.analytic_select_on (h : u.LocalFamily R m M H V)
    (P : ℝ → Set Phase → Prop)
    (real : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M, P t U.S ∧ u.Compatible t U)
    (ana : ∀ {s A : ℝ} {f : Angular}, 0 < s → 0 ≤ A → StripFunction s A f →
      AnalyticOnNhd ℂ f (strip s)) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch u.a (2*q.γ) R, Irrational x ∧
        ∃ U : Domain (H t) (V t) m M, P t U.S ∧ ∃ g : TiltGraph (H t) (V t) (1/2) 2 x 0,
          (∀ z, (z,g.mom z) ∈ U.S) ∧ AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ := by
  choose w hw using h.prepare
  have seq (x) (hx : x ∈ patch u.a (2*q.γ) R) : ∃ G, u.Sequence (w x hx) G := by
    obtain ⟨G,i,s,v⟩ := iterate (h.start x hx) (hw x hx)
    exact ⟨G,i,s,v⟩
  let _ : Nonempty (ℕ → Lift) := ⟨fun _ => u.seed⟩
  choose! G good using seq
  choose! F hol using fun x hx => ((good x hx).disc h.period).limit
  have hp : 0 < 2*q.γ := by linarith [q.hp]
  have mem : u.a ∈ patch u.a (2*q.γ) R :=
    ⟨retained_mono hp h.seed (by norm_num),by simp [h.radius.le]⟩
  have seed : F u.a 0 = 0 := by
    have t := (hol u.a mem).2.2 0 (mem_ball_self q.disc)
    apply tendsto_nhds_unique t
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [((good u.a mem).st n).fixed rfl]
    exact (h.period _ (mem_ball_self q.disc)).symm
  have realize : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M,
      P t U.S ∧ ∀ x ∈ patch u.a (2*q.γ) R, ∃ g : TiltGraph (H t) (V t) (1/2) 2 x (F x t).re,
        (∀ z, (z,g.mom z) ∈ U.S) ∧ AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ := by
    filter_upwards [real,(eventually_lt_nhds q.disc).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t real small pos
    obtain ⟨U,hP,comp⟩ := real
    have ht : (t:ℂ) ∈ ball (0:ℂ) q.ρ := by
      simpa [mem_ball,abs_of_pos (show 0 < t from pos)] using small
    refine ⟨U,hP,fun x hx => (good x hx).analytic_graph ana (h.label t ht) ht comp ?_⟩
    exact Complex.continuous_re.continuousAt.tendsto.comp ((hol x hx).2.2 _ ht)
  let family : GraphFamily u.a (2*q.γ) R F := {
    radius := h.radius
    ρ := q.ρ
    B := 1/2
    pos := q.disc
    zero := by rw [seed]; simp
    hol := fun x hx => (hol x hx).1
    bound := fun x hx => (hol x hx).2.1
    l := 1/2
    L := 2
    m := m
    M := M
    pl := by norm_num
    pL := by norm_num
    pm := h.pm
    pM := h.pM
    graphs := by
      filter_upwards [realize] with t ht
      obtain ⟨U,_,ex⟩ := ht
      choose graphs inside using ex
      refine ⟨H t,V t,graphs,?_⟩
      intro x hx y hy _
      have seg (z) := U.segment z _ _ ((inside x hx).1 z) ((inside y hy).1 z)
      exact ⟨fun z v hv => U.diff z v (seg z v hv),fun z v hv => U.curv z v (seg z v hv)⟩ }
  let target := fun t x => ∃ U : Domain (H t) (V t) m M, P t U.S ∧
    ∃ g : TiltGraph (H t) (V t) (1/2) 2 x 0,
      (∀ z, (z,g.mom z) ∈ U.S) ∧ AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ
  apply (select_graph (P := target) hp (by linarith [q.hg]) h.seed family ?_).imp
  · rintro T ⟨meas,sub,lim,ok⟩
    refine ⟨meas,sub,lim,?_⟩
    intro t ht
    obtain ⟨x,hx,irr,_,res⟩ := ok t ht
    exact ⟨x,hx,irr,res⟩
  · filter_upwards [realize] with t ht
    intro x hx eq
    obtain ⟨U,hP,ex⟩ := ht
    have g := ex x hx
    rw [eq] at g
    exact ⟨U,hP,g⟩

theorem LocalFamily.analytic_select (h : u.LocalFamily R m M H V)
    (ana : ∀ {s A : ℝ} {f : Angular}, 0 < s → 0 ≤ A → StripFunction s A f →
      AnalyticOnNhd ℂ f (strip s)) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch u.a (2*q.γ) R, Irrational x ∧
        ∃ U : Domain (H t) (V t) m M, ∃ g : TiltGraph (H t) (V t) (1/2) 2 x 0,
          (∀ z, (z,g.mom z) ∈ U.S) ∧ AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ := by
  simpa only [true_and] using h.analytic_select_on (fun _ _ => True)
    (by simpa only [true_and] using h.real) ana

end Setup

end PlasmaLean.Circular.CoilControl.Newton
