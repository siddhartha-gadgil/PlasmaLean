/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueExterior

/-! # Test the five charged populations on unchanged profiles -/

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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

/-- One joint version per observation time suffices, with errors
measured only on the charged part of the unchanged launch. -/
def Near (r : Physical d L hi α K) (Y : ℝ → RelJump.Square) (t η : ℝ) :=
  ∃ f : Species.Phase → ℝ, Bound
    ((Mild.marked slots ∩ {z | z.1 ∉ expand Λ W}).indicator (f - ⇑(Y t))) η ∧
    ∀ᵐ x, ∀ᵐ p ∂Species.μ, f (x, p) = r.cells t x p

theorem Near.error {r : Physical d L hi α K} (n : Near r Y t η)
    (h : Chamber d L hi) (j : Isotropic d L hi Y)
    (g : Radials b y L hi) (mw : MeasurableSet W) (ht : t ∈ Icc 0 10)
    (i : Blind G) (l : LipschitzWith C G) (v₀ : G 0 = 0)
    (s : U ⊆ (expand Λ W)ᶜ) :
    Stability.Error U ((C:ℝ)^2 * (Species.μ.real (allSlots L) * η^2))
      (fun z => G (r.cells t z) - G (sharpCells x y Λ t z)) := by
  obtain ⟨f,b,q⟩ := n
  have k := l.continuous.comp_stronglyMeasurable
    (show StronglyMeasurable (r.cells t) from
      r.traces.meas.comp_measurable (measurable_const.prodMk measurable_id))
  have u := Sharp.integrable x y G t d.length v₀
  apply i.gap l (fun z => Stability.covered g.cfg
    ⟨r.traces.box t z,r.traces.fuel t z,r.traces.support t z⟩)
    (g.sharp_covered ht Λ) (k.aestronglyMeasurable.sub u.aestronglyMeasurable) b
  have m : MeasurableSet (expand Λ W)ᶜ := (mw.preimage (by fun_prop)).compl
  filter_upwards [ae_restrict_of_ae q, ae_restrict_of_ae (exact_patches h j g mw ht),
    ae_restrict_of_ae_restrict_of_subset s (ae_restrict_mem m)] with z a e v'
  have w : z ∉ expand Λ W := v'
  filter_upwards [a,e w] with p u v
  simp [Set.indicator,Mild.marked,slots,w,u,v]

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
