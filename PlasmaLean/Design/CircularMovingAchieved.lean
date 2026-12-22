/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingChooseWindow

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

def AchievedWindow (K : ℝ → Map3) (G : Space → Space) (γ x t β u d : ℝ)
    (ρ B r N μ L s : ℝ) :=
  r ≤ d ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ u^2 ∧ δ ≤ 1/2 ∧
    SampleWindow K G (threeWindow γ δ x) t β ρ B r N μ L s

theorem achieved_window {K : ℝ → Map3} {G : Space → Space} {γ x t β u d α l : ℝ}
    {J : ℝ → Label} (hx : x ∈ retained γ 3) (pa : 0 < α) (pl : 0 < l) (pu : 0 < u)
    (pd : 0 < d) (ht : t ∈ Icc (0:ℝ) 1)
    (mark : ∀ i ∈ threeWindow γ α x, ∃ h : MarkedSeed (K i) (G ∘ K i) i β, J i = h.F)
    (data : PeriodicData (threeWindow γ α x) (fun i => induced (K i) (G ∘ K i)) J l) :
    ∃ ρ B r N μ L s : ℝ, 0 < ρ ∧ 0 < B ∧ r ∈ Ioc (0:ℝ) (ρ/2) ∧
      0 < μ ∧ 1 ≤ L ∧ 0 < s ∧ AchievedWindow K G γ x t β u d ρ B r N μ L s := by
  have ma : x ∈ threeWindow γ α x := ⟨hx,by simp [pa.le]⟩
  obtain ⟨seed,e⟩ := mark x ma
  obtain ⟨ρ,B,ε,pρ,pB,pe,real⟩ := data.real_near pl ma seed rfl e
  let δ := min α (min (ε/2) (min (u^2) (1/2)))
  have pos : 0 < δ := by unfold δ; positivity
  have lim : δ ≤ α ∧ δ ≤ ε/2 ∧ δ ≤ u^2 ∧ δ ≤ 1/2 := by
    simp only [← le_min_iff]
    exact le_rfl
  have sub : threeWindow γ δ x ⊆ threeWindow γ α x :=
    fun _ h => ⟨h.1,le_trans h.2 lim.1⟩
  have bd (y) (hy : y ∈ threeWindow γ δ x) :=
    real y ⟨sub hy,by
      rw [mem_ball,Real.dist_eq]
      exact lt_of_le_of_lt hy.2 (lt_of_le_of_lt lim.2.1 (half_lt_self pe))⟩
  have rest : PeriodicData (threeWindow γ δ x) (fun i => induced (K i) (G ∘ K i)) J l := by
    obtain ⟨⟨a,b,c,f⟩,p,q,z⟩ := data
    exact ⟨⟨a.restrict sub,b.restrict sub,c.restrict sub,f.restrict sub⟩,
      p.restrict sub,q.restrict sub,fun y hy => z y (sub hy)⟩
  have pr := lt_min pd (half_pos pρ)
  obtain ⟨s,N,μ,L,ps,pm,le,win⟩ :=
    sample_window (W := threeWindow γ δ x) ⟨x,hx,by simp [pos.le]⟩ (fun i hi => mark i (sub hi)) rest bd pl pρ pB pr ht
  exact ⟨ρ,B,_,N,μ,L,s,pρ,pB,⟨pr,min_le_right _ _⟩,pm,le,ps,min_le_left _ _,δ,pos,
    lim.2.2.1,lim.2.2.2,win⟩

end PlasmaLean.Circular.Construction.Flow
