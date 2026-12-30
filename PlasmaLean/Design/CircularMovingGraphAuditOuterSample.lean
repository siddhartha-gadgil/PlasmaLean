/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterSchedule

/-! # Simultaneous estimates at every retained slope and every sampled launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace OuterAudit

open MetricSheet MetricData.RealBounds SecantAudit
open PlasmaLean.Circular.Construction.Flow (SampleWindow)
open PlasmaLean.Circular.Construction.Flow.Persist (MarkedSeed)

/-- The relation to the marked tori and the full Hamiltonian estimates,
including the sharp secant and pointwise momentum conclusions. -/
structure Family {t m M β : ℝ} (K : ℝ → Map3) (G : Space → Space)
    (S : ℝ → MetricSheet t m M β) (W Y : Set ℝ) (s C : ℝ) : Prop where
  matchField : ∀ x ∈ W, (S x).g = induced (K x) (G ∘ K x) ∧
    ∃ a : MarkedSeed (K x) (G ∘ K x) x β, (S x).F = a.F
  estimates : Window S W Y s C

theorem accurate_mono {m M f D C L : ℝ} {S : GaugeSurface m M}
    (h : Accurate S f D L) (le : L ≤ C) : Accurate S f D C := by
  obtain ⟨k,a,b,c,q⟩ := h
  exact ⟨k,a,b,c,fun z => (q z).trans (mul_le_mul_of_nonneg_right le (sq_nonneg D))⟩

theorem sample {ρ B r N μ η γ s : ℝ} (κ : ℝ)
    (pρ : 0 < ρ) (pB : 0 < B) (hr : r ∈ Ioc (0:ℝ) (ρ/2))
    (pμ : 0 < μ) (pn : 1 ≤ N) (ps : 0 < s)
    (pe : 0 < η) (pg : 0 < γ) (ge : γ ≤ η) :
    let g := auxiliary η γ
    ∃ b C₀ ε : ℝ, 0 < b ∧ 0 < C₀ ∧ 0 < ε ∧
      ∀ C ≥ C₀, ∀ {K : ℝ → Map3} {G : Space → Space} {t a c β δ : ℝ},
      |a-κ| < 1/4 → |c-κ| < 1/4 → a ∈ retained η 3 →
      t ∈ Ioc (0:ℝ) 1 → √t < ε → 0 < δ → δ ≤ 1/2 → 2*δ+|a-c| ≤ √t →
      SampleWindow K G (threeWindow g δ a) t β ρ B r N μ N s →
      ∃ S : ℝ → MetricSheet t (lower ρ B) (upper B r) β,
        Family K G S (threeWindow γ δ a) (threeWindow γ δ c) b C := by
  intro g
  obtain ⟨p,le,lg⟩ := auxiliary_bounds pe pg
  obtain ⟨d,ε,eq,rad,cap,ep,pick⟩ := selection (r := r) (N := N) pρ pB pμ pn ps p lg κ
  obtain ⟨L,pl,ev⟩ := schedule d κ pρ pB hr cap rad pμ pn
  obtain ⟨A,pa,done⟩ := bounds pμ pn
  obtain ⟨δ',pd',ok⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev)
  refine ⟨d.s,max L A,min ε δ',d.ps,by positivity,lt_min ep pd',?_⟩
  intro C cl K G t a c β δ ha hc ma ht tiny pd dc wide win
  obtain ⟨tt,ds⟩ := lt_min_iff.mp tiny
  obtain ⟨S,info⟩ := pick K G ha hc ht tt dc win
  rw [eq] at info
  have dp := Real.sqrt_pos.2 ht.1
  have ready := ok (y := √t) (by rw [Real.dist_eq,sub_zero,abs_of_pos dp]; exact ds) dp rfl ht info
  have sub {u : ℝ} : threeWindow γ δ u ⊆ threeWindow g δ u :=
    fun _ h => ⟨smaller le h.1,h.2⟩
  have pm : 0 < lower ρ B := by unfold lower; positivity
  have pM : 0 < upper B r := by have := hr.1; unfold upper; positivity
  have lc := (le_max_left L A).trans cl
  have two (x) (hx : x ∈ threeWindow g δ a) (y) (hy : y ∈ threeWindow g δ a) (lt : y < x)
      (f) (hf : f ∈ threeWindow g δ c) :
      Accurate (S y).relative f (√t) C ∧ Accurate (S x).relative f (√t) C ∧
      0 < qmean (S y) ∧
      |(theta (S x) f - theta (S y) f)/(x-y) + 1/qmean (S y)| ≤ C*√t := by
    obtain ⟨w,v,u⟩ := width wide hx.2 hy.2 hf.2
    have fk : f ∈ threeWindow d.γ 1 κ := by
      rw [eq]
      exact ⟨hf.1,by change |f-κ| ≤ 1; linarith [abs_sub_le f c κ,show |f-c| ≤ δ from hf.2]⟩
    obtain ⟨l,k,e,j⟩ := ready x hx y hy lt f hf fk w v u
    exact ⟨accurate_mono l lc,accurate_mono k lc,e,j.trans
      (mul_le_mul_of_nonneg_right lc dp.le)⟩
  refine ⟨S,fun x hx => ⟨(info.seed x (sub hx)).1,(info.seed x (sub hx)).2.2.2⟩,
    Window.restrict (W := threeWindow g δ a) (Y := threeWindow g δ c)
      ⟨pm,pM,done C ((le_max_right _ _).trans cl) ht.1.le info.mark info.samples info.lip,
        ?_,?_,fun x hx y hy lt f hf => (two x hx y hy lt f hf).2.2⟩ sub sub⟩
  · intro x hx
    exact reality d.hr (info.seed x hx).2.2.1.pos (info.margin pρ pB hr cap ht.1.le hx)
  intro x hx f hf
  have center : a ∈ threeWindow g δ a := ⟨smaller (le.trans ge) ma,by simpa using pd.le⟩
  rcases lt_trichotomy x a with l|l|l
  · exact (two _ center _ hx l f hf).1
  · subst x
    obtain ⟨y,hy,up⟩ := partner pe pg pd ma
    exact (two _ hy _ center up f hf).1
  exact (two _ hx _ center l f hf).2.1

end OuterAudit
end PlasmaLean.Circular.CoilControl.Newton
