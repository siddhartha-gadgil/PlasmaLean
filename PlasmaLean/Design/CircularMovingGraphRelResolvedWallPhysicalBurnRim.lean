/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnStep

/-! # Pay for every initial electron, including the modified collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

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

namespace Fast
variable {n P m₀ C l H : ℝ} {z : Space} {A : Space →ₗ[ℝ] Space}

/-- Bound the entire initial inventory from the unchanged fraction
and a volume error. No dynamical estimate or scaling limit is used. -/
theorem stock_bound (d : Loaded b W S w Λ) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (cap : NumberCap J x C) (h : M * (w / Λ) ≤ 1 / 2) :
    inventorySize x J ε w Λ S ≤
      referenceStock v Λ (expand Λ W)ᶜ + Λ ^ 3 * volume.real W * C := by
  let E := expand Λ W
  have m : MeasurableSet E := mw.preimage (by fun_prop)
  have f : volume E ≠ ⊤ := (expand_bounded d.length bw).measure_lt_top.ne
  obtain ⟨i,a⟩ := amount_cut v d.length Eᶜ
  have j := (integrable_indicator_iff m).mpr (integrableOn_const (C:=C) f)
  have u := i.indicator m.compl
  have r : inventorySize x J ε w Λ S ≤
      ∫ z, Eᶜ.indicator (amount v Λ) z + E.indicator (fun _ => C) z := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z =>
      integral_nonneg fun p => (d.initial.cap (z,2,p)).1) (u.add j)
      (ae_of_all _ fun z => ?_)
    dsimp only
    by_cases k : z ∈ E
    · rw [indicator_of_notMem (notMem_compl_iff.mpr k),indicator_of_mem k,zero_add]
      exact cap d h z
    rw [indicator_of_mem (show z ∈ Eᶜ from k), indicator_of_notMem k,add_zero,amount_off d k]
  rw [integral_add u j,integral_indicator m.compl,integral_indicator_const _ m,
    a,smul_eq_mul,Setup.scaled_volume d.length mw] at r
  exact r

theorem stock_floor (v : Device τ β) (p : 0 < Λ)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W) :
    Λ ^ 3 * (Stability.pulseVolume v.v - volume.real W) ≤
      referenceStock v Λ (expand Λ W)ᶜ := by
  let E := expand Λ W
  have m : MeasurableSet E := mw.preimage (by fun_prop)
  have f : volume E ≠ ⊤ := (expand_bounded p bw).measure_lt_top.ne
  obtain ⟨i,a⟩ := amount_cut v p Eᶜ
  have c := (amount_cut v p univ).2.trans (referenceStock_full v p (subset_univ _))
  rw [setIntegral_univ] at c
  have e : (∫ z in E, amount v Λ z) ≤ ∫ _z in E, (1 : ℝ) :=
    integral_mono i.integrableOn (integrableOn_const f) fun z => (amount_nonneg v Λ z).2
  rw [setIntegral_const,smul_eq_mul,mul_one,Setup.scaled_volume p mw] at e
  have j := integral_add_compl m i
  rw [c,a] at j
  change _ ≤ referenceStock v Λ Eᶜ
  linarith only [e,j]

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
