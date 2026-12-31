/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioYield

/-! # Reference volumes for launch expenses on each side of the outer face -/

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



open Width

theorem launch_caps (p : FuelLimit d (129/128)) (q : Quiet d (outsideRegion v)ᶜ) :
    ∀ᵐ z, let n := ∫ t : Space, launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,2,t)
          n ≤ 129/128 ∧ (z ∉ expand Λ (outsideRegion v) → n ≤ 0.6) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law,p.2,q] with z j k m r
  have i : Setup.Reading (atPoint d.profile.data.total z) := Setup.point d.profile d.width z (j.trans k)
  have a : (∫ t : Space, launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,2,t)) =
      rawCount (atPoint d.profile.data.total z) 2 :=
    integral_congr_ae ((species_ae (j.trans k) 2).mono fun _ e => e.symm)
  dsimp only
  rw [a]
  exact ⟨by linarith only [m 0 (.inl rfl),i.deuterons],r⟩

/-- Two distinct support volumes, with different launch count bounds. -/
def insideVolume (v : Device τ β) (W : Set Space) := volume.real (W ∩ outsideRegion v)
def outsideVolume (v : Device τ β) (W : Set Space) := volume.real (W \ outsideRegion v)

def addedStock (v : Device τ β) (W : Set Space) :=
  129/128 * insideVolume v W + 0.6 * outsideVolume v W

theorem stock_cost (p : FuelLimit d (129/128)) (q : Quiet d (outsideRegion v)ᶜ)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W) :
    inventorySize x J ε w Λ S ≤ referenceStock v Λ (expand Λ W)ᶜ + Λ ^ 3 * addedStock v W := by
  let E := expand Λ W
  let O := expand Λ (outsideRegion v)
  have m : MeasurableSet E := mw.preimage (by fun_prop)
  have j : MeasurableSet (outsideRegion v) := v.v.dom.oo.measurableSet
  have o : MeasurableSet O := j.preimage (by fun_prop)
  have n := expand_bounded d.length bw
  obtain ⟨i,a⟩ := amount_cut v d.length Eᶜ
  have h₀ : volume (E ∩ O) ≠ ⊤ := (n.subset inter_subset_left).measure_lt_top.ne
  have h₂ : volume (E \ O) ≠ ⊤ := (n.subset sdiff_subset).measure_lt_top.ne
  have k := (integrable_indicator_iff (m.inter o)).mpr (integrableOn_const
    (C:=(129/128:ℝ)) h₀)
  have l := (integrable_indicator_iff (m.diff o)).mpr (integrableOn_const
    (C:=(0.6:ℝ)) h₂)
  have b₀ := i.indicator m.compl
  have r : inventorySize x J ε w Λ S ≤
      ∫ z, Eᶜ.indicator (amount v Λ) z +
        ((E ∩ O).indicator (fun _ => 129/128) z + (E \ O).indicator (fun _ => 0.6) z) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z =>
      integral_nonneg fun p => (d.initial.cap (z,2,p)).1) (b₀.add (k.add l)) ?_
    filter_upwards [launch_caps p q] with z t
    by_cases e : z ∈ E
    · by_cases g : z ∈ O
      · simpa [indicator,e,g] using t.1
      simpa [indicator,e,g] using t.2 g
    simp [indicator,e,amount_off d e]
  have h₁ : E ∩ O = expand Λ (W ∩ outsideRegion v) := rfl
  have h₂ : E \ O = expand Λ (W \ outsideRegion v) := rfl
  erw [integral_add b₀ (k.add l),integral_add k l,integral_indicator m.compl,
    integral_indicator_const _ (m.inter o),integral_indicator_const _ (m.diff o),
    a,h₁,h₂,smul_eq_mul,smul_eq_mul,Setup.scaled_volume d.length (mw.inter j),
    Setup.scaled_volume d.length (mw.diff j)] at r
  rw [addedStock,insideVolume,outsideVolume]
  linarith only [r]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
