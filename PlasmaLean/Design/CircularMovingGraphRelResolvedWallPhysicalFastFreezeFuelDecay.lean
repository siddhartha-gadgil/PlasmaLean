/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelOrder

/-! # No growth of either fuel density at any momentum in the radial model -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



theorem fuel_decrease (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    {s : ℝ} (a : s ∈ Icc (0:ℝ) 10) (p : s ≤ t) (j : t ≤ 10) :
    ∀ᵐ z ∂Species.ν, z.2.1 = 0 ∨ z.2.1 = 1 → Y t z ≤ Y s z := by
  let X := Y t - Y s
  let A := {z : Species.Phase | (z.2.1 = 0 ∨ z.2.1 = 1) ∧ 0 < X z}
  have m : MeasurableSet A :=
    ((measurable_snd.fst (measurableSet_singleton (0:Fin 6))).union
      (measurable_snd.fst (measurableSet_singleton (1:Fin 6)))).inter
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable X).measurable)
  let i := (Lp.memLp X).indicator m.nullMeasurableSet
  let Z := i.toLp _
  have e : ⇑Z =ᵐ[Species.ν] A.indicator (⇑X) := i.coeFn_toLp
  have r : FuelTest Z := by
    filter_upwards [e] with z k
    rw [k]
    by_cases n : z ∈ A
    · rw [indicator_of_mem n]
      exact ⟨n.2.le,fun _ => n.1⟩
    simp [n]
  have u : ⟪Z,X⟫ = ⟪Z,Z⟫ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [e] with z k
    by_cases n : z ∈ A
    · rw [k,indicator_of_mem n]
    rw [k,indicator_of_notMem n,inner_zero_left,inner_zero_left]
  have g : ⟪Z,X⟫ ≤ 0 := by
    rw [show X = Y t - Y s from rfl,inner_sub_right]
    exact sub_nonpos.mpr (fuel_test_monotone h f y r a ⟨a.1.trans p,j⟩ p)
  rw [u,real_inner_self_eq_norm_sq] at g
  have z : Z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm g (sq_nonneg _)))
  have w : A.indicator (⇑X) =ᵐ[Species.ν] 0 := e.symm.trans (by
    rw [z]
    exact Lp.coeFn_zero ℝ 2 Species.ν)
  filter_upwards [w,Lp.coeFn_sub (Y t) (Y s)] with x r l u
  by_contra! k
  have j : 0 < X x := by rw [show X = Y t - Y s from rfl,l,Pi.sub_apply];exact sub_pos.mpr k
  rw [indicator_of_mem (show x ∈ A from ⟨u,j⟩)] at r
  exact j.ne' r

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
