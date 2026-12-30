/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapTaylor

/-! # Uniform centered generators on compact parameter and momentum sets -/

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

namespace Tilt

open AngleTest Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single jump threshold works for an entire compact family, for all
frequencies in a bounded interval. -/
theorem operator_bounded (F : E → Space → ℝ) (K : Set E) (h : IsCompact K)
    {ρ L M : ℝ} (a : 0 < M)
    (d : ∀ e ∈ K, ∀ x : Space, ‖x‖ ∈ Icc ρ L → ContDiffAt ℝ 2 (Function.uncurry F) (e,x))
    (ε : ℝ) (q : 0 < ε) :
    ∃ r > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) r, ∀ e ∈ K, ∀ x : Space, ‖x‖ ∈ Icc ρ L →
      ∀ ν ∈ Icc (0:ℝ) M,
      |AngleTest.operator (F e) x ν δ - ν*AngleTest.lap (F e) x| ≤ ε := by
  have b := eventually_all.mpr (fun j => Lap.along j h d a (show 0 < ε/3 by positivity))
  obtain ⟨r,p,t⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp b
  refine ⟨r,p,?_⟩
  intro δ l e k x v ν u
  rw [axes,lap,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun j _ => t l j (e,x) ⟨k,v⟩ ν u)).trans ?_)
  simp
  linarith

theorem operator_uniform (F : E → Space → ℝ) (K : Set E) (h : IsCompact K)
    {ρ L α : ℝ} (p : 0 < ρ) (a : 0 ≤ α)
    (d : ∀ e ∈ K, ∀ x : Space, ‖x‖ ∈ Icc ρ L → ContDiffAt ℝ 2 (Function.uncurry F) (e,x))
    (ε : ℝ) (q : 0 < ε) :
    ∃ r > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) r, ∀ e ∈ K, ∀ x : Space, ‖x‖ ∈ Icc ρ L →
      |AngleTest.operator (F e) x (α/‖x‖^3) δ - (α/‖x‖^3)*AngleTest.lap (F e) x| ≤ ε := by
  obtain ⟨r,u,f⟩ := operator_bounded F K h (show 0 < α/ρ^3 + 1 by positivity) d ε q
  refine ⟨r,u,?_⟩
  intro δ l e k x v
  apply f δ l e k x v
  refine ⟨by positivity,le_trans ?_ (le_add_of_nonneg_right zero_le_one)⟩
  exact div_le_div_of_nonneg_left a (by positivity) (pow_le_pow_left₀ p.le v.1 _)

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
