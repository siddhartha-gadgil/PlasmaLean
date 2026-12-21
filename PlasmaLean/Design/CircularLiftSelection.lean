/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftOrbit

/-! # Density-one selection from local estimates around the seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric
namespace Setup
variable {q : Plan} {H V : ℝ → Ham} {R m M : ℝ} (u : Setup q)

/-- The hypotheses concern the seed, a fixed state neighborhood and
analytic preparation of a single admissible input. -/
structure LocalFamily (R m M : ℝ) (H V : ℝ → Ham) : Prop where
  radius : 0 < R
  pm : 0 < m
  pM : 0 < M
  seed : u.a ∈ retained (2*q.γ) 1
  period : ∀ t ∈ ball (0:ℂ) q.ρ, (u.seed t).b = 0
  label : ∀ t : ℝ, (t:ℂ) ∈ ball (0:ℂ) q.ρ → slice (u.seed t).X = Prod.fst
  start : ∀ x ∈ patch u.a (2*q.γ) R, u.Initial x
  prepare : ∀ x ∈ patch u.a (2*q.γ) R, ∃ w : Allowed q x, u.Prepared w
  real : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (H t) (V t) m M, u.Compatible t U

variable {u}

theorem LocalFamily.scheme (h : u.LocalFamily R m M H V) :
    ∃ s : Scheme u.a (2*q.γ) R H V, s.m = m ∧ s.M = M := by
  choose w hw using h.prepare
  have seq (x) (hx : x ∈ patch u.a (2*q.γ) R) : ∃ G, u.Sequence (w x hx) G := by
    obtain ⟨G,i,s,v⟩ := iterate (h.start x hx) (hw x hx)
    exact ⟨G,i,s,v⟩
  let _ : Nonempty (ℕ → Lift) := ⟨fun _ => u.seed⟩
  choose! G good using seq
  have hp : u.a ∈ patch u.a (2*q.γ) R := by
    refine ⟨retained_mono (by linarith [q.hp]) h.seed (by norm_num),?_⟩
    simp [h.radius.le]
  refine ⟨⟨q.run.budget,q.ρ,h.radius,q.disc,fun x i t => (G x i t).b,
    fun x hx => (good x hx).disc h.period,?_,m,M,h.pm,h.pM,?_⟩,rfl,rfl⟩
  · intro n
    rw [((good u.a hp).st n).fixed rfl]
    exact h.period _ (mem_ball_self q.disc)
  · filter_upwards [h.real,(eventually_lt_nhds q.disc).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t real small pos
    obtain ⟨U,comp⟩ := real
    have ht : (t:ℂ) ∈ ball (0:ℂ) q.ρ := by
      simpa [mem_ball,abs_of_pos (show 0 < t from pos)] using small
    exact ⟨U,fun x hx => (good x hx).orbit (h.label t ht) ht comp⟩

theorem LocalFamily.select (h : u.LocalFamily R m M H V) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch u.a (2*q.γ) R, Irrational x ∧
        ∃ U : Domain (H t) (V t) m M, ∃ g : TiltGraph (H t) (V t) (1/2) 2 x 0,
          ∀ z, (z,g.mom z) ∈ U.S := by
  obtain ⟨s,rfl,rfl⟩ := h.scheme
  exact s.select (by linarith [q.hp]) (by linarith [q.hg]) h.seed

end Setup

end PlasmaLean.Circular.CoilControl.Newton
