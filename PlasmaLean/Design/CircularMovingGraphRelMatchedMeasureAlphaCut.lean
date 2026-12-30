/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureAlpha
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatMeter

/-! # Activated helium energy on all cuts and all time windows -/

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

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)
variable {t : ℝ}


include g in
theorem Radials.alpha_rate (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ B) (ht : t ∈ Icc 0 10) (D : Set Space) :
    |alphaRate v.a.p U D t - referenceAlpha x y Λ D t| ≤ depositPrice b₀ hi*B := by
  have k := (g.deposit d tr h ht).cut D
  rw [Real.norm_eq_abs,Sharp.cut x y (Operation.deposit v.a.p) t d.length
      (deposit_zero _) D,Operation.reference_alpha (inventory x) ht,
      Operation.reference_alpha (inventory y) ht,smul_eq_mul,smul_eq_mul,one_mul] at k
  exact k

include g in
theorem Radials.alpha_between (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ B) (ht : t ∈ Icc 0 10) {s : ℝ} (hs : s ∈ Icc 0 t)
    (D : Set Space) :
    |(alphaEnergy v.a.p U D t - alphaEnergy v.a.p U D s) -
      (referenceHeat x y Λ D t - referenceHeat x y Λ D s)| ≤ depositPrice b₀ hi*B*(t-s) := by
  have hp := Icc_subset_Icc_right ht.2 hs
  obtain ⟨i,j⟩ := alpha_reference x y Λ D ht
  obtain ⟨i',j'⟩ := alpha_reference x y Λ D hp
  have c : IntervalIntegrable (alphaRate v.a.p U D) volume 0 t := deposit_integrable d tr ht D
  have c' : IntervalIntegrable (alphaRate v.a.p U D) volume 0 s := deposit_integrable d tr hp D
  have o := c'.symm.trans c
  have p := i'.symm.trans i
  rw [alphaEnergy,alphaEnergy,← j,← j',
    ← intervalIntegral.integral_add_adjacent_intervals c' o,
    ← intervalIntegral.integral_add_adjacent_intervals i' p,
    add_sub_cancel_left,add_sub_cancel_left,← intervalIntegral.integral_sub o p,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=depositPrice b₀ hi*B) ?_).trans_eq ?_
  · intro r hr
    rw [uIoc_of_le hs.2] at hr
    exact g.alpha_rate d tr h ⟨hs.1.trans hr.1.le,hr.2.trans ht.2⟩ D
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]

include g in
theorem Radials.alpha_energy (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ B) (ht : t ∈ Icc 0 10) (D : Set Space) :
    |alphaEnergy v.a.p U D t - referenceHeat x y Λ D t| ≤ depositPrice b₀ hi*B*t := by
  have m := g.alpha_between d tr h ht ⟨le_rfl,ht.1⟩ D
  have z : referenceHeat x y Λ D 0 = 0 := by
    rw [← (alpha_reference x y Λ D (by norm_num : (0:ℝ) ∈ Icc 0 10)).2]
    simp
  have z' : alphaEnergy v.a.p U D 0 = 0 := by simp [alphaEnergy]
  rwa [z,z',sub_zero,sub_zero,sub_zero] at m

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
