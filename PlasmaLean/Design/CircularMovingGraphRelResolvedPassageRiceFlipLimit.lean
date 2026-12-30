/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipAverage

/-! # Taking the sharp side limit in an interval charge -/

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


open Resolved.Maximal
variable {r : Measurement d} {A₀ D₀ U : Set Space} {G : ℝ → Phase → ℝ}
  {a₀ b₀ : I} {s δ η C : ℝ} {χ h : Space → ℝ} {u₀ : Jet Phase}

variable {f : ℕ → Kinetic.Book → ℝ → ℝ} {g : Kinetic.Book → ℝ → ℝ}

theorem bill_limit_at [IsFiniteMeasure P] (C Δ : ℝ)
    (m : ∀ n, Monitor (f n)) (ab : a₀ ≤ b₀)
    (q : ∀ t ∈ Icc (a₀:ℝ) b₀, ∀ᵐ z ∂P, Tendsto (fun n => f n z t) atTop (𝓝 (g z t))) :
    Tendsto (fun n => billAt P a₀ b₀ C Δ (f n)) atTop (𝓝 (billAt P a₀ b₀ C Δ g)) := by
  have l (t : ℝ) (b : t ∈ Icc (a₀:ℝ) b₀) :
      Tendsto (fun n => ∫ z, f n z t ∂P) atTop (𝓝 (∫ z, g z t ∂P)) := by
    exact tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => ((m n).mean _).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun z => (m n).norm z t) (q t b)
  have y : Tendsto (fun n => ∫ t in Ioc (a₀:ℝ) b₀, ∫ z, f n z t ∂P) atTop
      (𝓝 (∫ t in Ioc (a₀:ℝ) b₀, ∫ z, g z t ∂P)) := by
    exact tendsto_integral_of_dominated_convergence (fun _ => P.real univ)
      (fun n => (m n).average.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun t => (m n).value t)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t h => l _ (Ioc_subset_Icc_self h))
  exact (((l _ (right_mem_Icc.mpr ab)).const_mul C).add
    ((l _ (left_mem_Icc.mpr ab)).const_mul C)).add (y.const_mul _)

def heightSign (h : Space → ℝ) (x : Space) := if 0 < h x then (1:ℝ) else 0

theorem watch_sign (a : I) (m : MeasurableSet A₀) (ℓ : ℝ) (c : Continuous h) :
    Monitor (patchGap a A₀ ℓ (heightSign h) h) := by
  refine watch_gap a m ℓ ?_ ?_ c.measurable
  · exact Measurable.ite (measurableSet_lt measurable_const c.measurable)
      measurable_const measurable_const
  intro x
  unfold heightSign
  split <;> simp

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
