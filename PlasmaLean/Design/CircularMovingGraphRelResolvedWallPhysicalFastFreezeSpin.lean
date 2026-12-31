/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeCut

/-! # Electron count and gate throughout the initial angular transient -/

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



theorem spinning_count {X Z : Total} (y : Isotropic d L hi Y)
    (a : ⇑X =ᵐ[Species.ν] spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t)
    (e : ⇑Z =ᵐ[Species.ν] radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ)))) :
    ∀ᵐ z, ∀ i : Fin 6, rawCount (atPoint X z) i =
      rawCount (atPoint d.profile.data.total z) i := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top X,
    Measure.ae_ae_of_ae_prod a,RelFiber.curry_ae ENNReal.one_ne_top Z,
    Measure.ae_ae_of_ae_prod e,radial_count y (e.trans y.initial.symm)] with z b₀ b₁ c₀ c₁ u i
  let f := fun p : Space => launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,i,p)
  let ν := fun s : ℝ => α i / s^3
  have n : (fun p : Space => atPoint Z z (i,p)) =ᵐ[volume] Angular.part .scalar f :=
    species_ae (c₀.trans c₁) i
  have j : (fun p : Space => atPoint X z (i,p)) =ᵐ[volume] limitTrace f ν t :=
    species_ae (b₀.trans b₁) i
  have m : Integrable (Angular.part .scalar f) := (Measure.ae_count_iff.mp
    (L1.integrable_coeFn (atPoint Z z)).prod_right_ae i).congr n
  have k : Integrable (limitTrace f ν t) := (Measure.ae_count_iff.mp
    (L1.integrable_coeFn (atPoint X z)).prod_right_ae i).congr j
  have r : (∫ u, limitTrace f ν t u) = ∫ u, Angular.part .scalar f u := by
    rw [← sub_eq_zero,← integral_sub k m]
    have v : Angular.Split f := launch_split x (Spatial.chargeUnit ε) _ z i
    simpa only [mul_one] using Inventory.silent_integral v
      (show Invariant (fun _ => (1:ℝ)) from fun _ _ _ => rfl) ν t ((k.sub m).mul_const 1)
  exact (integral_congr_ae j).trans (r.trans ((integral_congr_ae n.symm).trans (u i)))

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
