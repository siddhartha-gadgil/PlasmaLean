/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerSelection

public import PlasmaLean.Design.CircularPowerGraph

/-! # The analytic period family before zero-current selection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric
namespace Setup
variable {q : Plan} {H V : ℝ → Ham} {R m M : ℝ} {u : Setup q}

theorem LocalFamily.winding_family (h : u.LocalFamily R m M H V)
    (P : ℝ → Set Phase → Prop)
    (real : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M, P t U.S ∧ u.Compatible t U)
    (ana : ∀ {s A : ℝ} {f : Angular}, 0 < s → 0 ≤ A → StripFunction s A f →
      AnalyticOnNhd ℂ f (strip s)) :
    ∃ F : ℝ → ℂ → ℂ, Nonempty (PeriodFamily u.a (2*q.γ) R F) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M,
      P t U.S ∧ ∀ x ∈ patch u.a (2*q.γ) R, ∃ g : TiltGraph (H t) (V t) (1/2) 2 x (F x t).re,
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
  exact ⟨F,⟨family.period⟩,realize⟩

end Setup

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {ω : ℝ} {n : ℕ} {g : Lift}

theorem winding_tube (P : ℝ → Set Phase → Prop)
    {H V : ℝ → Ham} {m M R : ℝ} (pm : 0 < m) (pM : 0 < M)
    (pe : 0 < q.e) (pr : 0 < R) (ha : u.a ∈ retained (2*q.γ) 1)
    (period : ∀ t ∈ ball (0:ℂ) q.ρ, (u.seed t).b = 0)
    (label : ∀ t : ℝ, (t:ℂ) ∈ ball (0:ℂ) q.ρ → slice (u.seed t).X = Prod.fst)
    (localData : ∀ x ∈ patch u.a (2*q.γ) R, Allowed q x ∧ u.Tube x)
    (real : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M, P t U.S ∧ u.Compatible t U) :
    ∃ R' : ℝ, ∃ F : ℝ → ℂ → ℂ, Nonempty (PeriodFamily u.a (2*q.γ) R' F) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M,
      P t U.S ∧ ∀ x ∈ patch u.a (2*q.γ) R', ∃ g : TiltGraph (H t) (V t) (1/2) 2 x (F x t).re,
        (∀ z, (z,g.mom z) ∈ U.S) ∧ AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ := by
  obtain ⟨δ,pd,half,small⟩ := small_window q pe
  have le := half.trans (half_le_self q.disc.le)
  let v := u.narrow δ pd le
  let r := min R (q.e/2)
  have inc : patch u.a (2*q.γ) r ⊆ patch u.a (2*q.γ) R := by
    have h : r ≤ R := min_le_left _ _
    exact inter_subset_inter_right _ (Icc_subset_Icc (by linarith) (by linarith))
  have p : v.LocalFamily r m M H V := by
    refine ⟨lt_min pr (half_pos pe),pm,pM,ha,fun t ht => period t (ball_subset_ball le ht),
      fun t ht => label t (ball_subset_ball le ht),?_,?_,?_⟩
    · intro x hx t ht z hz
      have mem : ‖t‖ < δ := by simpa [mem_ball,Plan.narrow] using ht
      have bd := (localData x (inc hx)).2.initial_bound (mem.trans_le half) hz
      have rad : r ≤ q.e/2 := min_le_right _ _
      have ax : |u.a-x| ≤ q.e/2 := abs_le.mpr (by
        have h : x ∈ Icc (u.a-r) (u.a+r) := hx.2
        constructor <;> linarith [h.1,h.2])
      change u.defect x u.seed t z ≤ q.e
      exact bd.trans (by linarith [small t mem])
    · intro x hx
      obtain ⟨w,h⟩ := localData x (inc hx)
      exact ⟨⟨w.hw,w.rate,w.cost⟩,(h.narrow δ pd le).prepared _⟩
    · filter_upwards [real] with t ht
      obtain ⟨U,_,comp⟩ := ht
      exact ⟨U,comp⟩
  exact ⟨r,p.winding_family P real strip_analytic⟩

end Setup

namespace Seed
variable {d : Settings} (u : Seed d)

theorem winding_family (P : ℝ → Set Phase → Prop)
    {H V : ℝ → Ham} {m M : ℝ} (pm : 0 < m) (pM : 0 < M)
    (h : u.setup.Tube u.a)
    (compat : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M, P t U.S ∧ u.setup.Compatible t U) :
    ∃ R : ℝ, ∃ F : ℝ → ℂ → ℂ, Nonempty (PeriodFamily u.a (2*d.γ) R F) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M,
      P t U.S ∧ ∀ x ∈ patch u.a (2*d.γ) R, ∃ g : TiltGraph (H t) (V t) (1/2) 2 x (F x t).re,
        (∀ z, (z,g.mom z) ∈ U.S) ∧ AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ := by
  refine Setup.winding_tube (u := u.wider) (R := 1) P pm pM (d.enlarge.choose u.a).pos
    one_pos u.retained_seed u.period u.label ?_ compat
  intro x hx
  refine ⟨(d.enlarge.choose u.a).ok x hx,u.move h ?_⟩
  have mem : x ∈ Icc (u.a-1) (u.a+1) := hx.2
  exact abs_le.mpr (by constructor <;> linarith [mem.1,mem.2])

end Seed

end PlasmaLean.Circular.CoilControl.Newton
