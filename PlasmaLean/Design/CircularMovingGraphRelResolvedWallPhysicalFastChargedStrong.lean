/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronSource
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastPulse
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalSelected

/-! # Convergence of charged densities uniformly over the neutron rate -/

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

namespace Charged

theorem independent (b : Family J x (Spatial.chargeUnit ε) M 10)
    (hi : Rel.Collision.A+7000 ≤ F) : Independent (gainFor b hi) := by
  intro x y h t
  filter_upwards [h,gain_without b hi h t] with z i k j
  rw [i j] at k
  exact sub_left_inj.mp k

theorem combine {t : ℝ} {G : Species.Phase → ℝ}
    (g : Bound ((Mild.marked slots).indicator (G - eval χ t)) ρ)
    (r : Bound (⇑(Y t) - eval χ t) η) :
    Bound ((Mild.marked slots).indicator (G - ⇑(Y t))) (ρ + η) := by
  have v := g.sub (bound r)
  rw [← cut_sub,sub_sub_sub_cancel_right] at v
  exact v

theorem Controlled.strong (f : Controlled d L hi) (y : Isotropic d L hi Y)
    (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc s (10:ℝ), ∃ F : Species.Phase → ℝ,
      Bound ((Mild.marked slots).indicator (F - ⇑(Y t))) η ∧
      ∀ᵐ x, ∀ᵐ z ∂Species.μ, F (x,z) = r.cells t x z := by
  obtain ⟨C,c,h⟩ := f.estimate (independent b hi)
  let a := η / (C+1)
  have q : 0 < a := by unfold a; positivity
  obtain ⟨χ,b,g⟩ := y.approximate a q
  obtain ⟨H,l,j⟩ := h s (Ioo_subset_Ioc_self p) a q χ b
  refine ⟨H,l,?_⟩
  intro α n w K r t ht
  obtain ⟨F,i,k⟩ := r.transfer_charged slots b.trial p.1 p.2 n (j α n w r.evolution) t ht
  have e' : a*C + a = η := by rw [show a*C + a = a * (C+1) by ring]; exact div_mul_cancel₀ _ (by positivity)
  exact ⟨F,(combine i (g t ⟨p.1.le.trans ht.1,ht.2⟩)).mono e'.le,k⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
