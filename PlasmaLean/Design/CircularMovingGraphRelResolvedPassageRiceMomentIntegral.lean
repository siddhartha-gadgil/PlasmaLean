/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentBound

/-! # Counting the layers of the powered delay -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}


variable {B C H δ₀ δ a Z₀ : ℝ} {U : Set Space} {p r h : ℝ}

open Moment

theorem ClockData.power_integral (h : ClockData P A i) (s : |σ| = 1) (u : 0 < p) :
    Integrable (powered A σ p) P ∧
    (∫ z, powered A σ p z ∂P) =
      ∫ x in (0:ℝ)..(10:ℝ)^p, dirLag P A σ (x ^ p⁻¹) := by
  have b := (h.finite σ s).mul_const ((10:ℝ)^p)
  have j (n : ℕ) := (paid (p:=p) h s n).1.aestronglyMeasurable
  have g := h.good.mono (fun _ k => samples_limit k u σ)
  have lim := tendsto_integral_of_dominated_convergence _ j b
    (fun n => ae_of_all _ (samples_bound A σ p n)) g
  simp_rw [(paid h s _).2] at lim
  refine ⟨Integrable.mono' b (aestronglyMeasurable_of_tendsto_ae atTop j g) ?_,
    tendsto_nhds_unique lim (mesh_limit (by positivity) ?_)⟩
  · filter_upwards [g] with z k
    exact le_of_tendsto k.norm (Eventually.of_forall fun n => samples_bound _ _ _ n _)
  intro x l y _ e
  exact h.dir_anti s (Real.rpow_le_rpow l.1 e (by positivity))

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
