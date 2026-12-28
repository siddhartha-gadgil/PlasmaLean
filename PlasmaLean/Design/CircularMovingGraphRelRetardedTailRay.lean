/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailSplit

/-! # The normal multiplier with high momentum mass kept explicit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tail


variable {A L C B R : ℝ} {g : Total} {K : Space → ℝ} {a : Space} {Φ : Phase → ℝ}
    {m : Fin 6 → ℝ} {b : Symbol}

theorem box_abs (u : Box C g) : ∀ᵐ z ∂ν, ‖g z‖ ≤ C :=
  by
    filter_upwards [u] with z h
    exact (Real.norm_of_nonneg h.1).trans_le h.2

theorem ray_cost (pm : ∀ i, 0 < m i) (e : Smooth b) (A S : ℝ) :
    ∃ B ≥ 0, ∀ {K : Space → ℝ} (t s : ℝ), |t-s| ≤ S → ∀ w : Ray, ∀ z : Phase,
      z.2.2 ∈ closedBall 0 A →
        ‖eval (rayTest K t w (multiplier m b w)) s z‖ ≤ |K (z.1 - (t-s) • (w:Space))| * B := by
  obtain ⟨D,pd,h⟩ := normal_bounds (c := 0) pm e (fun _ => continuous_const) A
  refine ⟨|S| * D,by positivity,?_⟩
  intro K t s hs w z hz
  simp only [eval,rayTest,multiplier,norm_mul,Real.norm_eq_abs]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hs.trans (le_abs_self _)) (abs_nonneg _))
    (h _ w _ hz).2.1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem ray_uniform (pm : ∀ i, 0 < m i) (e : Smooth b) (C A S : ℝ) :
    ∃ M ≥ 0, ∀ L, ∃ N ≥ 0,
      ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K → (∫ x, |K x|) ≤ 1 →
      ∀ {g : Total}, (∀ᵐ z ∂ν, ‖g z‖ ≤ C) →
      (∀ᵐ z ∂ν, z.2.2 ∉ closedBall (0:Space) L → g z = 0) →
      ∀ t s : ℝ, |t-s| ≤ S → ∀ w : Ray, |moment (rayTest K t w (multiplier m b w)) s g| ≤
        M + N * probe A g K ((t-s) • (w:Space)) := by
  obtain ⟨B,p,u⟩ := ray_cost pm e A S
  refine ⟨Species.μ.real (allSlots A) * (|C| * B),by positivity,?_⟩
  intro L
  obtain ⟨R,r,d⟩ := ray_cost pm e L S
  refine ⟨R,r,?_⟩
  intro K ck hk nk g m₀ off t s y w
  rw [← Real.norm_eq_abs,moment]
  exact (norm_integral_le_integral_norm _).trans
    (split_cost ck.continuous hk nk p r m₀ off (u t s y w) (d t s y w))

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
