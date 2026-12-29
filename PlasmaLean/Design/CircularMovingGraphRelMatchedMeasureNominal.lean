/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureAlphaCut

/-! # The homogeneous reserve and gain slack on each cut -/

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


def measuredStock (U : ℝ → Space → Cell) (D : Set Space) :=
  ∫ z in D, rawCount (U 0 z) 2

def referenceStock (v : Device τ β) (Λ : ℝ) (D : Set Space) :=
  volume.real (D ∩ scaledInner v.v Λ) +
    0.9*volume.real (D ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ))

theorem referenceStock_full (v : Device τ β) (pl : 0 < Λ)
    {D : Set Space} (k : scaledOuter v.v Λ ⊆ D) :
    referenceStock v Λ D = Λ^3*Stability.pulseVolume v.v := by
  have j : scaledInner v.v Λ ⊆ scaledOuter v.v Λ := preimage_mono v.v.dom.nested
  have i : volume.real (scaledInner v.v Λ) = Λ^3*volume.real (core v.v.R v.v.z) :=
    Dilation.volume_scale pl v.v.dom.oi.measurableSet
  have o : volume.real (scaledOuter v.v Λ \ scaledInner v.v Λ) =
      Λ^3*volume.real (core v.v.S v.v.w \ core v.v.R v.v.z) :=
    Dilation.volume_scale pl (v.v.dom.oo.measurableSet.diff v.v.dom.oi.measurableSet)
  rw [referenceStock,inter_eq_right.mpr (j.trans k),inter_eq_right.mpr (sdiff_subset.trans k),
    i,o,Stability.pulseVolume]
  ring

theorem Compared.measuredStock (h : Compared U x y Λ B) (l : 0 < Λ)
    (u : StronglyMeasurable (U 0)) (D : Set Space) :
    |measuredStock U D - referenceStock v Λ D| ≤ B := by
  have ht : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have i := (h.stocks l ht u 2).cut D
  have a : Measurements x ((inventory x).cell 0) 0 := (inventory x).test ht
  have b : Measurements y ((inventory y).cell 0) 0 := (inventory y).test ht
  rw [Real.norm_eq_abs,Sharp.cut x y (fun w => rawCount w 2) 0 l (raw_zero _) D,
    a.electron ht,b.electron ht,smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ (0.9:ℝ)] at i
  exact i

def gainSlack (x : Zone v.a c 1) (y : Zone v.a c 0.9) :=
  min (17589*x.s.burn 10 - 16.398*50) (17589*y.s.burn 10 - 16.398*50)

theorem gainSlack_pos (x : Zone v.a c 1) (y : Zone v.a c 0.9) : 0 < gainSlack x y :=
  lt_min (by linarith only [x.gain_pair.1]) (by linarith only [y.gain_pair.1])

theorem reference_gain (x : Zone v.a c 1) (y : Zone v.a c 0.9) (Λ : ℝ) (D : Set Space) :
    gainSlack x y*referenceStock v Λ D ≤ 17589*referenceYield x y Λ D 10 -
      16.398*(50*referenceStock v Λ D) := by
  have a : gainSlack x y ≤ 17589*x.s.burn 10 - 16.398*50 := min_le_left ..
  have b : gainSlack x y ≤ 17589*y.s.burn 10 - 16.398*50 := min_le_right ..
  have i : 0 ≤ volume.real (D ∩ scaledInner v.v Λ) := measureReal_nonneg
  have o : 0 ≤ volume.real (D ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ)) := measureReal_nonneg
  unfold referenceYield referenceStock
  linarith only [mul_le_mul_of_nonneg_right a i,mul_le_mul_of_nonneg_right b o]

theorem reference_reserve (x : Zone v.a c 1) (y : Zone v.a c 0.9) (Λ : ℝ)
    (D : Set Space) (ht : t ∈ Icc 0 10) :
    0.0111*referenceStock v Λ D*t ≤ 3500*referenceYield x y Λ D t - referenceHeat x y Λ D t := by
  have a : 0.0111*t ≤ 3500*x.s.burn t-x.deposited.total t := x.deposit ht
  have b : 0.0111*t ≤ 3500*y.s.burn t-y.deposited.total t := y.deposit ht
  have i : 0 ≤ volume.real (D ∩ scaledInner v.v Λ) := measureReal_nonneg
  have o : 0 ≤ volume.real (D ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ)) := measureReal_nonneg
  unfold referenceYield referenceStock referenceHeat
  linarith only [mul_le_mul_of_nonneg_right a i,mul_le_mul_of_nonneg_right b o]

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
