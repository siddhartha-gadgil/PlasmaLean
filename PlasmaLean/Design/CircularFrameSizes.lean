/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGaugeJets
public import PlasmaLean.Design.CircularStageJets
public import PlasmaLean.Design.CircularReducedSizes
public import PlasmaLean.Design.CircularForcingJet

/-! # Simultaneous low and high estimates in the moving frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation


theorem Solver.frame_sizes {τ K M : ℝ} (solve : Solver K τ) (ht : τ ≠ 0)
    (hK : 1 ≤ K) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ {s r δ ε c μ : ℝ} {E : Plane → Plane} {Y W : ℝ → Plane}
      {g : ℝ → ℝ}, Stage τ s r δ E k Y c → δ ≤ 1/2 → GoodFrequency τ s r → s ≠ 0 →
      SmallError 300 ε 1 5 E → ε ≤ 1 → (∀ t, HasDerivAt (embed r Y) (W t) t) →
      GaugeJets M τ s (shift τ s r) μ k E (embed r Y) W g →
      ∃ ξ η b, FrameStep τ s (shift τ s r) c E (embed r Y) W ξ (fun x => g x*η x) b ∧
        |b| ≤ 1/(k:ℝ)^52 ∧ Jet 0 0 1 ((1/(k:ℝ)^52)/(2*M)) ξ ∧
        Jet 0 0 1 ((1/(k:ℝ)^52)/(2*M)) η ∧ Jet 258 0 k ((k:ℝ)^10) ξ ∧
        Jet 258 0 k ((k:ℝ)^10) η := by
  obtain ⟨U,hu,lo⟩ := forcing_jet 6 M hM
  obtain ⟨V,_,hi⟩ := forcing_jet 264 M hM
  let H := max U V
  obtain ⟨N,sz⟩ := reduced_sizes K M H τ hK hM (hu.trans (le_max_left _ _)) ht
  obtain ⟨L,res⟩ := residual_jets τ
  refine ⟨max 1 (max N L),?_⟩
  intro k hk s r δ ε c μ E Y W g st hd hf hs sm he dx jg
  obtain ⟨k1,rest⟩ := max_le_iff.mp hk
  obtain ⟨kn,kl⟩ := max_le_iff.mp rest
  have kg : (1:ℝ) ≤ k := by exact_mod_cast k1
  obtain ⟨l₁,l₂,h₁,h₂⟩ := res k kl st hd hf.1 hs sm he
  have p := jg.inverse.low (by norm_num : 6 ≤ 264) le_rfl
  obtain ⟨bl,dl⟩ := lo le_rfl hs rfl (jg.denom.low (by norm_num) le_rfl)
    (jg.slopeJet.low (by norm_num) le_rfl) p l₁ l₂
  have grow : U*(1/(k:ℝ)^53) ≤ H*(1/(k:ℝ)^53) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  obtain ⟨ξ,η,b,sol⟩ := solve.reduced hf ht hs jg.lower jg.upper hM hK
    (bl.weaken le_rfl le_rfl grow) p (dl.weaken le_rfl (by norm_num) grow)
    (jg.shearJet.low (by norm_num) (by norm_num)) jg.closeP jg.closeC
  have hw (t : ℝ) : (W (t+shift τ s r)).1 ≠ 0 := by
    linarith [st.tangent_lower hd dx (t+shift τ s r)]
  refine ⟨ξ,η,b,sol.step.frame hs hw jg.positive jg.equation,?_⟩
  have ph := jg.inverse.drop kg le_rfl (Nat.zero_le _) le_rfl
  obtain ⟨bh,dh⟩ := hi kg hs rfl (jg.denom.drop kg le_rfl (Nat.zero_le _) le_rfl)
    (jg.slopeJet.drop kg le_rfl (Nat.zero_le _) le_rfl) ph h₁ h₂
  have grow' : V*(k:ℝ)^3 ≤ H*(k:ℝ)^3 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact sz k kn sol (bh.weaken kg le_rfl grow') ph (dh.weaken kg (by norm_num) grow')
    (jg.shearJet.drop kg (by norm_num) (by norm_num) le_rfl)

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
