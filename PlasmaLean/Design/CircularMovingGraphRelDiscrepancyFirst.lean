/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPrefix

/-! # Pass the stopped sequence to the limit before shrinking the comparison scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

open Column Column.Sheet Column.Change Rel.Transfer Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Column.Change.WeakSpin

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    {S A C R ε K : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {g : Fin 6 → Spacetime → Space → ℝ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z ι : ℕ → ℕ}
    {M : Fin 6 → XP → ℝ} {δ : ℕ → ℝ}
    {D : Set Space} {φ χ : Weight} {ψ : Spacetime → ℝ} {W : Fin 6 → ℝ → ℝ}
    {U : Spacetime → Values} {V : ℕ → Spacetime → Values} {F₀ : ℕ → Profile}

variable (p : Prefix c r S A C R D τ f a s F z ι g Q K δ V U F₀ M)
include p

theorem Prefix.fixed {J : ℝ} (b : Envelope A D R ε φ ψ W)
    (v : ∀ i, ContDiff ℝ 2 (χ i)) (k : ∀ i, HasCompactSupport (χ i))
    (h : Tendsto (fun n => launch φ χ (F₀ n)) atTop (𝓝 J)) :
    0 ≤ J + (K * form (zone A D L) (probe ψ W) M +
        residualCost (zone A D R) φ (c.source Q) (generator masses (charges e) angle U χ)) +
      (form (zone A D L) (adjointLimit masses (charges e) angle U φ) M +
        profileCost (zone A D R) (c.phase r) χ (adjointLimit masses (charges e) angle U φ)) := by
  have t := b.localTest
  have q := integrable_source c r p.source t.closed A R
  have react := sample_limit c r p.data p.mono p.limit p.short t.closed b.integrable b.weight b.positive
  have l := p.dynamics.residual_tendsto (charges e) t v k q
  have m := p.dynamics.form_tendsto (charges e) t p.cap (c.limit_box r)
    p.data p.mono p.limit p.short
  have u := p.dynamics.profile_tendsto (charges e) t
    (χ:=χ) ⟨fun i => (v i).continuous,k⟩ (c.limit_box r)
  apply ge_of_tendsto ((h.add ((react.const_mul K).add l)).add (m.add u))
  filter_upwards [p.tests] with n h₀
  obtain ⟨τn,G,w,Z⟩ := h₀
  have y := p.cost _ p.target p.short.le τn w b
  have d (i) (x : XP) (j : x.2 ∉ closedBall 0 L) :
      difference (fun i => centered F a z i (ι n)) (c.phase r) i x = 0 := by
    simp [difference,centered,p.data.out i _ _ _ j,c.phase_off r i _ _ j]
  refine (Z.split t p.cap (fun i => (v i).of_le (by norm_num)) k
    (centered_meas p.data _) (c.limit_box r)
    (centered_range p.data τn p.short.le w (c.limit_box r)) d
    (integrable_physical w t.closed R) q
    (fun i => (p.dynamics.operators (charges e) v k i).1.integrable n)
    (fun i => (p.dynamics.operators (charges e) t.smooth t.compact i).2.integrable n)).trans ?_
  exact add_le_add (add_le_add le_rfl (add_le_add y le_rfl)) le_rfl

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
