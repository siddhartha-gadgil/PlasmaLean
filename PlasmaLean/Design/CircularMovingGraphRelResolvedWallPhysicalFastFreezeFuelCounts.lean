/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelDecay

/-! # Separate local fuel count ceilings on the radial path -/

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



theorem fuel_count_decrease (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    (p : t ∈ Icc (0:ℝ) 10) {X : Total} (q : ⇑X =ᵐ[Species.ν] ⇑(Y t)) :
    ∀ᵐ z, ∀ i : Fin 6, i = 0 ∨ i = 1 →
      rawCount (atPoint X z) i ≤ rawCount (atPoint d.profile.data.total z) i := by
  have a : (0:ℝ) ∈ Icc 0 10 := by norm_num
  obtain ⟨Z,e,_⟩ := h.full y a
  filter_upwards [Measure.ae_ae_of_ae_prod (fuel_decrease h f y a p.1 p.2),
    Measure.ae_ae_of_ae_prod q,Measure.ae_ae_of_ae_prod e,
    RelFiber.curry_ae ENNReal.one_ne_top X,RelFiber.curry_ae ENNReal.one_ne_top Z,
    radial_count y e] with z j k l x w u i g
  rw [← u i]
  refine integral_mono_ae (Measure.ae_count_iff.mp
    (L1.integrable_coeFn (atPoint X z)).prod_right_ae i) (Measure.ae_count_iff.mp
    (L1.integrable_coeFn (atPoint Z z)).prod_right_ae i) ?_
  filter_upwards [species_ae j i,species_ae (x.trans k) i,species_ae (w.trans l) i]
    with p a b c
  exact b.trans_le ((a g).trans_eq c.symm)

theorem FuelLimit.ceiling {N : ℝ} (u : FuelLimit d N)
    (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    (p : t ∈ Icc (0:ℝ) 10) {X : Total} (q : ⇑X =ᵐ[Species.ν] ⇑(Y t)) :
    ∀ᵐ z, ∀ i : Fin 6, i = 0 ∨ i = 1 → rawCount (atPoint X z) i ≤ N/2 := by
  filter_upwards [fuel_count_decrease h f y p q,u.2] with _ j k i g
  exact (j i g).trans (k i g)

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
