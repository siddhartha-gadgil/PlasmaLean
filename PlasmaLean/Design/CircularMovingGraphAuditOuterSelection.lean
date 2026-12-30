/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterWindow

/-! # Select one strip without forgetting the underlying complex samples -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace OuterAudit

open MetricSheet MetricData.RealBounds
open PlasmaLean.Circular.Construction.Flow (marked_sample SampleWindow)
open PlasmaLean.Circular.Construction.Flow.Persist (MarkedSeed)

structure Data {t β : ℝ} (K : ℝ → Map3) (G : Space → Space) (d : Settings)
    (W Y : Set ℝ) (ρ B r N μ L : ℝ)
    (S : ℝ → MetricSheet t (lower ρ B) (upper B r) β) : Prop where
  seed : ∀ x ∈ W, (S x).g = induced (K x) (G ∘ K x) ∧ (S x).r = r ∧
    (S x).g.RealBounds (S x).F ρ B ∧
    ∃ h : MarkedSeed (K x) (G ∘ K x) x β, (S x).F = h.F
  mark : ∀ x ∈ W, (S x).MarkedStrip x d.s
  samples : ∀ x ∈ W, ∀ z ∈ strip d.s, (S x).SampleAt N μ z
  lip : ∀ x ∈ W, ∀ y ∈ W, y < x → ∀ z ∈ strip d.s,
    ‖(S x).sample z 0 1 - (S y).sample z 0 1‖ ≤ (x-y)*L
  tube : ∀ x ∈ W, ∀ y ∈ W, y < x →
    ∀ {σ U V : ℝ} (run : Schedule d.s σ (7*√t) U V d.r) {A Q : ℝ}
      (h : (S y).Comparison (S x) (d.plan run) x y (√t) A A A Q),
      ∀ f ∈ Y, h.pair.setup.Tube f

theorem selection {ρ B r N μ L s γ : ℝ} (pρ : 0 < ρ) (pB : 0 < B)
    (pμ : 0 < μ) (pl : 1 ≤ L) (ps : 0 < s) (pg : 0 < γ) (lg : γ ≤ 1) (κ : ℝ) :
    ∃ (d : Settings) (ε : ℝ), d.γ = γ ∧ d.ρ = 4 ∧ d.r ≤ radius ρ B ∧ 0 < ε ∧
      ∀ (K : ℝ → Map3) (G : Space → Space) {t a b β δ : ℝ},
      |a-κ| < 1/4 → |b-κ| < 1/4 → t ∈ Ioc (0:ℝ) 1 → √t < ε → δ ≤ 1/2 →
      SampleWindow K G (threeWindow γ δ a) t β ρ B r N μ L s →
      ∃ S : ℝ → MetricSheet t (lower ρ B) (upper B r) β,
        Data K G d (threeWindow d.γ δ a) (threeWindow d.γ δ b) ρ B r N μ L S := by
  obtain ⟨R,C,bd⟩ := sample_bounds N pμ
  obtain ⟨s',p',le,tw⟩ := bd.twist_width ps pρ pB
  have pm : 0 < lower ρ B := by unfold lower; positivity
  have cap : 0 < radius ρ B := by unfold radius; positivity
  obtain ⟨d,ε,eq,eq',rd,pe,fit⟩ := fit_settings pg lg p' bd.pr bd.pc pm cap L (|κ|+1)
  refine ⟨d,ε,eq,eq',rd,pe,?_⟩
  intro K G t a b β δ ha hb ht tiny ds win
  have f := fit (√t) ⟨Real.sqrt_pos.2 ht.1,tiny⟩
  obtain ⟨S,info,lip⟩ := win
  rw [← eq] at info lip
  have sub : Newton.strip s' ⊆ Newton.strip s :=
    fun _ h => ⟨h.1.trans_le le,h.2.trans_le le⟩
  have sub' : Newton.strip d.s ⊆ Newton.strip s' := by
    have e : d.s ≤ s' := by linarith [d.hr,f.room]
    exact fun _ h => ⟨h.1.trans_le e,h.2.trans_le e⟩
  have near {c i : ℝ} (hc : |c-κ| < 1/4) (hi : i ∈ threeWindow d.γ δ c) : |i| ≤ |κ|+1 := by
    have v : |i-c| ≤ δ := hi.2
    linarith [abs_sub_abs_le_abs_sub i κ,abs_sub_le i c κ]
  refine ⟨S,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨g,e,h,mk,_⟩ := info x hx
    exact ⟨g,e,h,mk⟩
  · intro x hx
    obtain ⟨g,_,_,⟨h,ident⟩,_,an⟩ := info x hx
    exact marked_sample pμ ⟨_,_,h,g,ident⟩ (fun _ hz => an _ (sub (sub' hz)))
  · intro x hx z hz
    exact (info x hx).2.2.2.2.2 z (sub (sub' hz))
  · intro x hx y hy lt z hz
    exact lip x hx y hy lt z (sub (sub' hz))
  intro x hx y hy lt σ U V run A Q h freq hf
  have pair := lip x hx y hy lt
  obtain ⟨_,_,_,_,tp,k⟩ := info x hx
  obtain ⟨_,_,real,_,sp,g⟩ := info y hy
  apply h.full_tube bd sp tp f.room f.small f.rad (zero_le_one.trans pl)
    (near ha hy) (near hb hf) f.cap f.top f.energy f.velocity
  intro z hz
  exact ⟨g z (sub hz),k z (sub hz),pair z (sub hz),
    f.lower.trans (tw _ real ⟨ht.1.le,ht.2⟩ sp g z hz)⟩

end OuterAudit
end PlasmaLean.Circular.CoilControl.Newton
