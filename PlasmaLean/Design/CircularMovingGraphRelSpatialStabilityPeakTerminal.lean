/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakNearby

/-! # Closing the endpoint of an integrated work estimate -/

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

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

variable {τ β R₀ : ℝ} {V : Atlas} {Z : ℝ × Space → ℝ} {x z : Space}
    {v : ℝ≥0} {γ : ℝ → Space}
variable {ρ M N P R δ d : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {h : ∀ i, Measurable (rate i)} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {K' : Space → ℝ}


def finalWork (S β V Z : ℝ) := S * (β + V + V + Z) + 3

theorem terminal_time (ps : 0 < S) (J : ℝ) :
    ∃ τ ∈ Ioo 0 S, (S-τ)*J ≤ 1 := by
  let ε := min (S/2) (1/(|J|+1))
  have p : 0 < ε := by unfold ε; positivity
  have l : ε ≤ S/2 := min_le_left _ _
  have q : ε ≤ 1/(|J|+1) := min_le_right _ _
  refine ⟨S-ε,⟨sub_pos.mpr (l.trans_lt (half_lt_self ps)),sub_lt_self _ p⟩,?_⟩
  rw [sub_sub_cancel]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    p.le).trans ((le_div_iff₀ (by positivity)).mp q)

theorem terminal {V Z : ℝ} (budget : Tail.Budget r C d A L S J) (pt : 0 ≤ τ)
    (st : τ ≤ T) (short : (S-τ)*J ≤ 1) (pv : 0 ≤ V) (pb : 0 ≤ β) (pz : 0 ≤ Z)
    (a : PathCap.Budget v (E k p u) τ (τ*β + 1 + τ*(V+V+Z) + 1)) :
    PathCap.Budget v (E k p u) T (finalWork S β V Z) := by
  intro γ h
  have c : Continuous (fun t => ‖(E k p u).val t (γ t)‖) :=
    ((E k p u).cont.comp (continuous_id.prodMk h.continuous)).norm
  have q := intervalIntegral.integral_mono_on (μ:=volume) st
    (c.intervalIntegrable τ T) (intervalIntegrable_const (c:=J))
    (fun t ht => (field_bound budget (Icc_subset_Icc_left pt ht) (γ t)).1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at q
  have z := q.trans ((mul_le_mul_of_nonneg_right
    (sub_le_sub_right budget.caps.time τ) budget.price).trans short)
  have b := a γ h
  rw [PathCap.cost] at b ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 τ)
    (c.intervalIntegrable τ T)]
  have l := mul_le_mul_of_nonneg_right (st.trans budget.caps.time)
    (show 0 ≤ β+V+V+Z by positivity)
  unfold finalWork
  linarith only [b,z,l]

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
