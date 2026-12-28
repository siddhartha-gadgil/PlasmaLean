/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailWork
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailAngular
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPass

/-! # Uniform data for the split retarded estimate -/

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

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)



variable {A L C H S J t : ℝ} {K : Space → ℝ} {b : Symbol} {c : Profile}

structure Budget (_r : Pulse a h m pm k p D δ R x₀ u₀ u f) (C H A L S J : ℝ) : Prop where
  caps : Caps _r C H L S
  threshold : P ≤ A
  initial : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 A → x₀ z = 0
  fixed : ∀ s ∈ Icc 0 T, size k p u H s ≤ J

theorem probe_mono {f g : Total} {B : ℝ} (b : ∀ᵐ x, mass A g x ≤ B * mass A f x)
    (ck : Continuous K) (hk : HasCompactSupport K) (a : Space) :
    probe A g K a ≤ B * probe A f K a := by
  rw [probe,probe,← integral_const_mul]
  apply integral_mono_ae (probe_int ck hk A g a) ((probe_int ck hk A f a).const_mul B)
  filter_upwards [b] with x h
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_left_comm ..)

variable {r}

theorem Budget.launch (a : Budget r C H A L S J) :
    ∀ᵐ z ∂ν, ‖x₀ z‖ ≤ C := by
  rw [← r.initial]
  exact box_abs ((r.evolution.box 0 ⟨le_rfl,p⟩).mono (a.caps.phase 0 ⟨le_rfl,p⟩))

theorem Budget.price (a : Budget r C H A L S J) : 0 ≤ J :=
  (zero_le_one.trans (size_one _ _ _ _ _)).trans (a.fixed 0 ⟨le_rfl,p⟩)

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
