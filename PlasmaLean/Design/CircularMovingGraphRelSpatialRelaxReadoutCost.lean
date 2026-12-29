/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxMargins

/-! # Volume control of the current error at both endpoints -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

namespace Aperture

open Conduction
variable {H h e a b u v t Λ δ : ℝ} {g : ℝ → ℝ}

variable {τ b₀ c ε : ℝ} {d : Device τ b₀}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)


theorem price (w : Step h e g) (p : 0 < e) (l : |a| ≤ h) (u : |b| ≤ h)
    (he : 0 < ε) (pl : 0 < Λ) (ht : t ∈ Icc (0:ℝ) 10)
    (t₁ : Thin (collar d.v (SI.light*Λ) (SI.light*13)) (SI.light*Λ) a e δ)
    (t₂ : Thin (collar d.v (SI.light*Λ) (SI.light*13)) (SI.light*Λ) b e δ) :
    |currentSI r (cut (sharp a b)) t - currentSI r (cut (gate g h a b)) t| ≤
      2*δ*SI.light*cap ε P N L * Λ := by
  let D := SI.light*Λ
  have pd : 0 < D := mul_pos light_pos pl
  let U := collar d.v D (SI.light*13)
  let S := margins U D a b e
  have k : IsCompact U := collar_compact d.v pd _
  have m : MeasurableSet S := (k.measurableSet.inter (edge_meas ..)).union
    (k.measurableSet.inter (edge_meas ..))
  have f : volume S ≠ ⊤ := measure_ne_top_of_subset
    (union_subset inter_subset_left inter_subset_left) k.measure_ne_top
  have i : Integrable (S.indicator (fun _ => D⁻¹ * cap ε P N L)) :=
    (integrable_indicator_iff m).mpr (integrableOn_const f)
  rw [gap_eq r w he pl ht,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i (gap_bound r w p l u he pl ht)).trans ?_
  rw [integral_indicator_const _ m,smul_eq_mul]
  have n := mul_nonneg (inv_pos.mpr pd).le (cap_nonneg ε P N L)
  have o : volume.real S ≤ D^2 * (2*δ) := margin_volume t₁ t₂
  refine (mul_le_mul_of_nonneg_right o n).trans (le_of_eq ?_)
  calc
    _ = 2*δ * D * cap ε P N L := by field_simp
    _ = _ := by unfold D; ring

end Aperture

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
