/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonColumn

/-! # Strong convergence on arbitrary compact subsets of the identified column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Common
open Column Column.Sheet Column.Change.Wedge Rotate Rel.Kernel.Local.Reaction
open Transport

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P D Z L d par angle H l r₀)
    {S B t C R ρ : ℝ} {U : Spacetime → Values} {A : Set Space}
    {g W : SpaceSlots} {b : Space} {m : Fin 6 → Remove.Domain → ℝ} {f : Cone.Box}
    {Y : Space → MaxwellGroup.Fiber} {H₀ : Space → Space}

open Rel.Transfer Column.Change
variable {V : ℕ → Spacetime → Values} {Q : LineSlots} {G : SpaceSlots}
    {τ : ℕ → ℝ} {v : ℕ → ℝ → Total} {a : ℕ → Space} {s : Sensors}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {I : Species.Phase → ℝ} {K C₀ : ℝ}


open Discrepancy.Comparison

theorem fields (j : Observed c r g W Y H₀ B V b ρ U)
    (i : ∀ n, IntegrableOn (V n) (window T b ρ)) (sub : A ⊆ ball b ρ)
    (off : ∀ᵐ y ∂region T A, fieldGap c r U y = 0) :
    Tendsto (fun n => ∫ y, fieldGap c r (V n) y ∂region T A) atTop (𝓝 0) := by
  have h : region T A ≤ volume.restrict (window T b ρ) :=
    Measure.restrict_mono (show sectionSet T A ⊆ window T b ρ from
      fun _ a => ⟨a.1,sub a.2⟩) le_rfl
  have t : Tendsto (fun n => ∫ x, ‖V n x - U x‖ ∂region T A) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => integral_mono_measure h (ae_of_all _ fun _ => norm_nonneg _)
        ((i n).sub j.finite).norm) j.limit
  refine (gap_limit c r (fun n => Integrable.mono_measure (i n) h) (Integrable.mono_measure j.finite h) t).congr
    fun n => integral_congr_ae ?_
  filter_upwards [off] with y hy
  rw [hy,sub_zero,Real.norm_of_nonneg (gap_nonneg c r _ _)]

theorem phase_limit {G : ℕ → XP → ℝ} {V : XP → ℝ}
    (w : Weak (Discrepancy.phase S L) G V) (short : T ≤ S)
    (k : IsCompact A) (off : ∀ᵐ y ∂zone T A L, V y = 0) :
    Tendsto (fun n => ∫ y, G n y ∂zone T A L) atTop (𝓝 0) := by
  have ms := (section_meas T k.measurableSet).prod (measurableSet_closedBall (x:=(0:Space)) (ε:=L))
  have e : (Discrepancy.phase S L).restrict (sectionSet T A ×ˢ closedBall (0:Space) L) =
      zone T A L := by
    have sub : (sectionSet T A ×ˢ closedBall (0:Space) L) ⊆ Pulse.slab S ×ˢ closedBall (0:Space) L :=
      fun _ a => ⟨Ioo_subset_Ioo_right short a.1.1,a.2⟩
    rw [Discrepancy.phase,Average.ν,zone,sectionMeasure,Measure.prod_restrict,Measure.prod_restrict,
      Measure.restrict_restrict ms,inter_eq_left.mpr sub]
  have d := w.localize ms
  rw [e] at d
  let : IsFiniteMeasure (zone T A L) := zone_finite T L k
  have t := d (fun _ => 1) (integrable_const _)
  simpa only [one_mul,integral_eq_zero_of_ae off] using t

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
