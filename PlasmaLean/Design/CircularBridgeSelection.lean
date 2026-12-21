/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBridgeJet

/-! # Zero-period drops from a holomorphic family on retained windings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- Only the scalar period is interpolated. The predicate P can include
the original field equations, which are used only on the retained set. -/
theorem select_period {a γ R : ℝ} {F : ℝ → ℂ → ℂ} {P : ℝ → ℝ → Prop}
    (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ 1)
    (p : PeriodFamily a γ R F)
    (good : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ patch a γ R, (F x t).re = 0 → P t x) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch a γ R, Irrational x ∧ (F x t).re = 0 ∧ P t x := by
  obtain ⟨d⟩ := bridge_exists hp hg ha p.radius
  have ma := retained_mono hp ha (by norm_num : 1 ≤ 3)
  have orig : a ∈ patch a γ R := ⟨ma,by simp [p.radius.le]⟩
  have ht : a ∈ Icc (a-d.r) (a+d.r) := by simp [d.pos.le]
  let Q := fun (t x : ℝ) => x ∈ patch a γ R ∧ (F x t).re = 0 ∧ P t x
  have give (t : ℝ) (gt : ∀ x ∈ patch a γ R, (F x t).re = 0 → P t x)
      (x : ℝ) (hx : x ∈ Icc (a-d.r) (a+d.r)) (mx : x ∈ retained (γ/2) 3)
      (z : d.extend (realJet F 0) x t = 0) : Q t x := by
    have mem : x ∈ patch a γ R := ⟨mx,by constructor <;> linarith [hx.1,hx.2,d.small]⟩
    rw [d.fixed _ hx mx] at z
    have eq : (F x t).re = 0 := by simpa [realJet] using z
    exact ⟨mem,eq,gt x mem eq⟩
  apply (select_drop (P := Q) (b := d.extend (realJet F 0)) hp hg ha ?_).imp
  · rintro T ⟨m,sub,lim,ok⟩
    refine ⟨m,sub,lim,?_⟩
    intro t mt
    obtain ⟨x,_,irr,_,mem,hx⟩ := ok t mt
    exact ⟨x,mem,irr,hx⟩
  · rcases seed_order (p.analytic orig) (by simpa [realJet] using p.zero) with
      flat|⟨k,K,c,pk,pc,cen,seed⟩
    · left
      filter_upwards [flat,good] with t z gt
      have eq : d.extend (realJet F 0) a t = 0 := by rw [d.fixed _ ht ma]; exact z
      exact ⟨eq,give t gt a ht ma eq⟩
    · right
      obtain ⟨j,rad⟩ := p.jet d ma pk pc cen seed
      refine ⟨j,?_⟩
      rw [rad]
      exact good.mono give

end PlasmaLean.Circular.CoilControl
