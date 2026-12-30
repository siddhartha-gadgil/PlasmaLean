/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureMeter
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCosts
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityNormalized

/-! # Normalized electron comparison with the exact pressure volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P 10 L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}

open Rel.Transfer PhaseData


theorem readable (tr : Trace a m U) (t : ℝ) : StronglyMeasurable (U t) :=
  tr.meas.comp_measurable (measurable_const.prodMk measurable_id)

theorem Sharp.electrons (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (l : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    (∫ z, rawCount (sharpCells x y Λ t z) 2) = Λ^3*Stability.pulseVolume v.v := by
  have u := Sharp.whole x y (fun h => rawCount h 2) t l (raw_zero 2)
  have a : Measurements x ((inventory x).cell t) t := (inventory x).test ht
  have b : Measurements y ((inventory y).cell t) t := (inventory y).test ht
  rw [u,a.electron ht,b.electron ht,
    smul_eq_mul,smul_eq_mul,Stability.pulseVolume]
  unfold Mollifier.inside outsideRegion
  ring

theorem Compared.stock (h : Compared U x y Λ B) (l : 0 < Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) (u : StronglyMeasurable (U t)) :
    |(∫ z, rawCount (U t z) 2) - Λ^3*Stability.pulseVolume v.v| ≤ B := by
  rw [← Sharp.electrons x y l ht,← Real.norm_eq_abs]
  exact (h.stocks l ht u 2).whole

theorem normalize_area {F G K : ℝ} (l : 0 < Λ) (h : |F-Λ^3*G| ≤ K*Λ^2) :
    |F/Λ^3-G| ≤ K/Λ := by
  have p : 0 < Λ^3 := by positivity
  rw [show F/Λ^3-G = (F-Λ^3*G)/Λ^3 by field_simp,abs_div,abs_of_pos p]
  exact (div_le_div_of_nonneg_right h p.le).trans_eq (by field_simp)

theorem Compared.electrons (h : Compared U x y Λ (C*Λ^2)) (l : 0 < Λ)
    (u : StronglyMeasurable (U 0)) :
    |Stability.electrons U Λ - Stability.pulseVolume v.v| ≤ C/Λ :=
  normalize_area l (h.stock l (by norm_num : (0:ℝ) ∈ Icc 0 10) u)

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
