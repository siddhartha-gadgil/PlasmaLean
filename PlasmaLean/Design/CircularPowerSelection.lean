/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerAnalytic
public import PlasmaLean.Design.CircularPowerFamily

/-! # Analytic straightening at zero poloidal period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {ω : ℝ} {n : ℕ} {g : Lift}

theorem analytic_tube_selection_on (P : ℝ → Set Phase → Prop)
    {H V : ℝ → Ham} {m M R : ℝ} (pm : 0 < m) (pM : 0 < M)
    (pe : 0 < q.e) (pr : 0 < R) (ha : u.a ∈ retained (2*q.γ) 1)
    (period : ∀ t ∈ ball (0:ℂ) q.ρ, (u.seed t).b = 0)
    (label : ∀ t : ℝ, (t:ℂ) ∈ ball (0:ℂ) q.ρ → slice (u.seed t).X = Prod.fst)
    (localData : ∀ x ∈ patch u.a (2*q.γ) R, Allowed q x ∧ u.Tube x)
    (real : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M, P t U.S ∧ u.Compatible t U) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch u.a (2*q.γ) R, Irrational x ∧
        ∃ U : Domain (H t) (V t) m M, P t U.S ∧ ∃ g : TiltGraph (H t) (V t) (1/2) 2 x 0,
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
  obtain ⟨T,mt,pt,lim,ok⟩ := p.analytic_select_on P real strip_analytic
  refine ⟨T,mt,pt,lim,?_⟩
  intro t ht
  obtain ⟨x,hx,irr,ex⟩ := ok t ht
  exact ⟨x,inc hx,irr,ex⟩

theorem analytic_tube_selection {H V : ℝ → Ham} {m M R : ℝ} (pm : 0 < m) (pM : 0 < M)
    (pe : 0 < q.e) (pr : 0 < R) (ha : u.a ∈ retained (2*q.γ) 1)
    (period : ∀ t ∈ ball (0:ℂ) q.ρ, (u.seed t).b = 0)
    (label : ∀ t : ℝ, (t:ℂ) ∈ ball (0:ℂ) q.ρ → slice (u.seed t).X = Prod.fst)
    (localData : ∀ x ∈ patch u.a (2*q.γ) R, Allowed q x ∧ u.Tube x)
    (real : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M, u.Compatible t U) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch u.a (2*q.γ) R, Irrational x ∧
        ∃ U : Domain (H t) (V t) m M, ∃ g : TiltGraph (H t) (V t) (1/2) 2 x 0,
          (∀ z, (z,g.mom z) ∈ U.S) ∧ AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ := by
  simpa only [true_and] using analytic_tube_selection_on (u := u) (H := H) (V := V)
    (fun _ _ => True) pm pM pe pr ha period label localData (by simpa only [true_and] using real)

end Setup


namespace Seed
variable {d : Settings} (u : Seed d)

theorem analytic_selection_on (P : ℝ → Set Phase → Prop)
    {H V : ℝ → Ham} {m M : ℝ} (pm : 0 < m) (pM : 0 < M)
    (h : u.setup.Tube u.a)
    (compat : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M, P t U.S ∧ u.setup.Compatible t U) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch u.a (2*d.γ) 1, Irrational x ∧
        ∃ U : Domain (H t) (V t) m M, P t U.S ∧ ∃ g : TiltGraph (H t) (V t) (1/2) 2 x 0,
          (∀ z, (z,g.mom z) ∈ U.S) ∧ AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ := by
  refine Setup.analytic_tube_selection_on (u := u.wider) (R := 1) P pm pM (d.enlarge.choose u.a).pos
    one_pos u.retained_seed u.period u.label ?_ compat
  intro x hx
  refine ⟨(d.enlarge.choose u.a).ok x hx,u.move h ?_⟩
  have mem : x ∈ Icc (u.a-1) (u.a+1) := hx.2
  exact abs_le.mpr (by constructor <;> linarith [mem.1,mem.2])

theorem analytic_selection {H V : ℝ → Ham} {m M : ℝ} (pm : 0 < m) (pM : 0 < M)
    (h : u.setup.Tube u.a)
    (compat : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M, u.setup.Compatible t U) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch u.a (2*d.γ) 1, Irrational x ∧
        ∃ U : Domain (H t) (V t) m M, ∃ g : TiltGraph (H t) (V t) (1/2) 2 x 0,
          (∀ z, (z,g.mom z) ∈ U.S) ∧ AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ := by
  simpa only [true_and] using u.analytic_selection_on (H := H) (V := V) (fun _ _ => True)
    pm pM h (by simpa only [true_and] using compat)

end Seed



end PlasmaLean.Circular.CoilControl.Newton
