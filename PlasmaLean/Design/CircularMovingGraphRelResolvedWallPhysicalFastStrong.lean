/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMeshed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalTransfer

/-! # Strong convergence of the actual time slices at every positive delay -/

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
open scoped Classical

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

/-- Strong L² convergence, uniformly in observation time after any
fixed positive delay. A measurable representative is chosen at each
time so no measurability of the diagonal of L¹ representatives is used. -/
theorem Controlled.strong (f : Controlled d L hi) (y : Isotropic d L hi Y)
    (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
      ∀ t ∈ Icc s (10:ℝ), ∃ F : Species.Phase → ℝ,
        Bound (F - ⇑(Y t)) η ∧ ∀ᵐ x, ∀ᵐ z ∂Species.μ, F (x,z) = r.cells t x z := by
  obtain ⟨M,m,h⟩ := f.comparison
  let a := η / (M+1)
  have q : 0 < a := by unfold a; positivity
  obtain ⟨χ,b,g⟩ := y.approximate a q
  filter_upwards [h s (Ioo_subset_Ioc_self p) a q χ b,
    eventually_ge_atTop (0 : Fin 6 → ℝ)] with α w n K r t ht
  obtain ⟨F,i,j⟩ := r.transfer b.trial p.1 p.2 n (w r.evolution) t ht
  have u := i.sub (g t ⟨p.1.le.trans ht.1,ht.2⟩)
  rw [sub_sub_sub_cancel_right] at u
  have e' : a*M + a = η := by rw [show a*M + a = a * (M+1) by ring]; exact div_mul_cancel₀ _ (by positivity)
  exact ⟨F,u.mono e'.le,j⟩

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
