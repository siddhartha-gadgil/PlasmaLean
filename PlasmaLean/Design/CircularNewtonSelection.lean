/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonScheme

/-! # Density-one selection directly from estimates on approximate graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- The retained winding carries an actual straightened solution with
zero poloidal period. The construction of the iterates and uniform
bounds in Scheme is a separate analytic problem. -/
theorem Scheme.select {a γ R : ℝ} {H V : ℝ → Ham} (p : Scheme a γ R H V)
    (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ 1) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch a γ R, Irrational x ∧
        ∃ U : Domain (H t) (V t) p.m p.M, ∃ g : TiltGraph (H t) (V t) (1/2) 2 x 0,
          ∀ z, (z,g.mom z) ∈ U.S := by
  obtain ⟨F,bound,seed,realize⟩ := p.realize
  have mem : a ∈ patch a γ R :=
    ⟨retained_mono hp ha (by norm_num),by simp [p.radius.le]⟩
  let family : GraphFamily a γ R F := {
    radius := p.radius
    ρ := p.ρ
    B := 1/2
    pos := p.pos
    zero := by rw [seed mem]; simp
    hol := fun x hx => (bound x hx).1
    bound := fun x hx => (bound x hx).2
    l := 1/2
    L := 2
    m := p.m
    M := p.M
    pl := by norm_num
    pL := by norm_num
    pm := p.pm
    pM := p.pM
    graphs := by
      filter_upwards [realize] with t ht
      obtain ⟨U,ex⟩ := ht
      choose G inside using ex
      refine ⟨H t,V t,G,?_⟩
      intro x hx y hy _
      have seg (z) := U.segment z _ _ (inside x hx z) (inside y hy z)
      exact ⟨fun z u hu => U.diff z u (seg z u hu),fun z u hu => U.curv z u (seg z u hu)⟩ }
  let P := fun t x => ∃ U : Domain (H t) (V t) p.m p.M,
    ∃ g : TiltGraph (H t) (V t) (1/2) 2 x 0, ∀ z, (z,g.mom z) ∈ U.S
  apply (select_graph (P := P) hp hg ha family ?_).imp
  · rintro T ⟨m,sub,lim,ok⟩
    refine ⟨m,sub,lim,?_⟩
    intro t ht
    obtain ⟨x,hx,irr,_,good⟩ := ok t ht
    exact ⟨x,hx,irr,good⟩
  · filter_upwards [realize] with t ht
    intro x hx eq
    obtain ⟨U,ex⟩ := ht
    have g := ex x hx
    rw [eq] at g
    exact ⟨U,g⟩

end PlasmaLean.Circular.CoilControl.Newton
