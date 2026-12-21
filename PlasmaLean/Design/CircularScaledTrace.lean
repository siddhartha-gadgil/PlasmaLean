/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledPotential

/-! # Realizing the signed current branch with controlled scalar potentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace ImmersedSeed
variable {K B : Map3} {ω γ : ℝ} (h : ImmersedSeed K B ω)

include h in
theorem controlled_band (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1) :
    ∃ W : Angular, slice W = h.F ∧ ∃ σ : ℝ, 0 < σ ∧ AnalyticOnNhd ℂ W (strip σ) ∧
    ∃ r s L D c C : ℝ, 0 < r ∧ 0 < s ∧ 0 < D ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, D*u^2/2 < σ/8 ∧ ∃ x ∈ retained γ 3, |x| ≤ |ω|+1 ∧ u^2 < |x-ω| ∧ |x-ω| < 2*u^2 ∧
        0 < ω*(x-ω) ∧ ∃ b : ℝ, 0 < ω*b ∧ c*u^2 < |b| ∧ |b| < C*u^2 ∧
        ∃ a : WindingTrace K B (u^3) x r b, PotentialControl a.F W s L (D*u^2) x := by
  obtain ⟨a,eq,σ,pσ,an,_⟩ := h.scaled_surface
  obtain ⟨r,s,L,D,c,C,pr,ps,pD,pc,pC,good⟩ := a.scaled_band pg lg ha
  refine ⟨a.l.W,eq,σ,pσ,an,r,s/2,L,D,c,C,pr,half_pos ps,pD,pc,pC,?_⟩
  have small : ∀ᶠ u : ℝ in 𝓝[>] 0, D*u^2 < min (min (σ/4) (s/4)) (1/2) :=
    (show Continuous (fun u : ℝ => D*u^2) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simp [pσ,ps] : D*(0:ℝ)^2 < min (min (σ/4) (s/4)) (1/2)))
  have tiny : ∀ᶠ u : ℝ in 𝓝[>] 0, 2*u^2 < 1 :=
    (show Continuous (fun u : ℝ => 2*u^2) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by norm_num : 2*(0:ℝ)^2 < 1))
  filter_upwards [small,tiny,good] with u h1 h2 hu
  simp only [lt_min_iff] at h1
  obtain ⟨x,mx,lo,hi,sg,b,bg,bl,bh,G,tr,af,aa,ctl⟩ := hu
  obtain ⟨A,e⟩ := h.realizeWithPotential tr af aa
  refine ⟨by linarith [h1.1.1],x,mx,?_,lo,hi,sg,b,bg,bl,bh,A,?_⟩
  · linarith [abs_sub_abs_le_abs_sub x ω]
  rw [e]
  exact ctl.potential ps (by linarith [h1.1.2]) h1.2.le

end ImmersedSeed

end PlasmaLean.Circular.CoilControl.Newton
