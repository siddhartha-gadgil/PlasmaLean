/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSampleWindow

/-! # A fixed range of real and complex metric coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

open MetricData.RealBounds

open MetricSheet

theorem choose_window {ρ B r N μ L s γ : ℝ} (pρ : 0 < ρ) (pB : 0 < B)
    (pμ : 0 < μ) (pl : 1 ≤ L) (ps : 0 < s) (pg : 0 < γ) (lg : γ ≤ 1) (κ : ℝ) :
    ∃ (d : Settings) (ε : ℝ), d.γ = γ ∧ d.ρ = 4 ∧ d.r ≤ radius ρ B ∧ 0 < ε ∧
      ∀ (K : ℝ → Map3) (G : Space → Space) {t a b β w u δ : ℝ},
      |a-κ| < 1/4 → |b-κ| < 1/4 → t ∈ Ioc (0:ℝ) 1 → √t < ε →
      0 < δ → δ ≤ u^2 → δ ≤ 1/2 → r ≤ w →
      SampleWindow K G (threeWindow γ δ a) t β ρ B r N μ L s →
      UniformWindow K G d t a b β w u ρ B r N μ L := by
  obtain ⟨R,C,bd⟩ := sample_bounds N pμ
  obtain ⟨s',p',le,tw⟩ := bd.twist_width ps pρ pB
  have pm : 0 < lower ρ B := by unfold lower; positivity
  have cap : 0 < radius ρ B := by unfold radius; positivity
  obtain ⟨d,ε,eq,eq',rd,pe,fit⟩ := fit_settings pg lg p' bd.pr bd.pc pm cap L (|κ|+1)
  refine ⟨d,ε,eq,eq',rd,pe,?_⟩
  intro K G t a b β w u δ ha hb ht tiny pd du ds rw' win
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
  refine ⟨δ,S,pd,du,ds,rw',?_,?_⟩
  · intro x hx
    obtain ⟨g,e,bd',⟨h,ident⟩,_,an⟩ := info x hx
    exact ⟨g,e,bd',marked_sample pμ ⟨_,_,h,g,ident⟩ (fun _ hz => an _ (sub (sub' hz))),
      fun _ hz => (an _ (sub (sub' hz))).1.1.1⟩
  intro x hx y hy lt
  have pair := lip x hx y hy lt
  constructor
  · intro z hz
    exact (norm_fst_le _).trans (pair z (sub (sub' hz)))
  intro σ U V run A Q h freq hf
  obtain ⟨_,_,_,_,tp,k⟩ := info x hx
  obtain ⟨_,_,real,_,sp,g⟩ := info y hy
  apply h.full_tube bd sp tp f.room f.small f.rad (zero_le_one.trans pl)
    (near ha hy) (near hb hf) f.cap f.top f.energy f.velocity
  intro z hz
  exact ⟨g z (sub hz),k z (sub hz),pair z (sub hz),
    f.lower.trans (tw _ real ⟨ht.1.le,ht.2⟩ sp g z hz)⟩

end PlasmaLean.Circular.Construction.Flow
