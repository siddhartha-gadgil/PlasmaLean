/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureAbsorbed

/-! # Homogeneous helium deposition and reserve on arbitrary cuts -/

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


def alphaRate (b : Calibrated) (U : ℝ → Space → Cell) (D : Set Space) (t : ℝ) :=
  ∫ z in D, Operation.deposit b (U t z)

def alphaEnergy (b : Calibrated) (U : ℝ → Space → Cell) (D : Set Space) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, alphaRate b U D s

def referenceAlpha (x : Zone v.a c 1) (y : Zone v.a c 0.9) (Λ : ℝ) (D : Set Space) (t : ℝ) :=
  volume.real (D ∩ scaledInner v.v Λ) * x.deposited.rate t +
  volume.real (D ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ)) *
    (0.9*y.deposited.rate t)

def referenceHeat (x : Zone v.a c 1) (y : Zone v.a c 0.9) (Λ : ℝ) (D : Set Space) (t : ℝ) :=
  volume.real (D ∩ scaledInner v.v Λ) * x.deposited.total t +
  volume.real (D ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ)) *
    (0.9*y.deposited.total t)

theorem alpha_reference (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (Λ : ℝ) (D : Set Space) (ht : t ∈ Icc 0 10) :
    IntervalIntegrable (referenceAlpha x y Λ D) volume 0 t ∧
    (∫ s in (0:ℝ)..t, referenceAlpha x y Λ D s) = referenceHeat x y Λ D t := by
  have c {n : ℝ} (z : Zone v.a c n) :
      IntervalIntegrable z.deposited.rate volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 10)).mp
      z.deposited.integrable).mono_set (Icc_subset_Icc_right ht.2)
  have i := (c x).const_mul (volume.real (D ∩ scaledInner v.v Λ))
  have j := ((c y).const_mul 0.9).const_mul
    (volume.real (D ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ)))
  refine ⟨i.add j,?_⟩
  unfold referenceAlpha referenceHeat Contract.PulseRate.total
  rw [intervalIntegral.integral_add i j,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
