/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipBin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankIntegral

/-! # Averaging over the starting time bounds directional changes by a capped length -/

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

variable [IsFiniteMeasure P]

theorem lagged_meas (P : Measure Kinetic.Book) [IsFiniteMeasure P] (o : IsOpen A) (σ : ℝ) :
    Measurable (Function.uncurry (fun a t : ℝ => massAt P A σ a (a+t))) := by
  have m : Measurable (Function.uncurry (fun (u : ℝ × ℝ) (z : Kinetic.Book) =>
      switchSide A σ u.1 (u.1+u.2) z)) :=
    switch_meas o.measurableSet σ measurable_snd measurable_fst.fst
      (measurable_fst.fst.add measurable_fst.snd)
  exact (StronglyMeasurable.integral_prod_right (ν:=P) m.stronglyMeasurable).measurable

theorem lagged_int (P : Measure Kinetic.Book) [IsFiniteMeasure P] (o : IsOpen A) (σ d : ℝ) :
    Integrable (Function.uncurry (fun a t : ℝ => massAt P A σ a (a+t)))
      ((volume.restrict (Ioc (1:ℝ) 2)).prod (volume.restrict (Ioc (0:ℝ) d))) :=
  Integrable.of_bound (lagged_meas P o σ).aestronglyMeasurable (P.real univ)
    (ae_of_all _ fun m => (watch_switch o σ m.1).value (m.1+m.2))

theorem lagged_cost (h : ClockData P A i) (o : IsOpen A) (q : |σ| = 1)
    (pd : 0 < Δ) (j : t ∈ Icc 0 Δ) (w : 2+t ≤ 10) :
    IntegrableOn (fun a => massAt P A σ a (a+t)) (Ioc (1:ℝ) 2) ∧
    (∫ a in Ioc (1:ℝ) 2, massAt P A σ a (a+t)) ≤ dirTotal P A σ Δ := by
  have m : Monitor (fun z a => switchSide A σ a (a+t) z) :=
    ⟨switch_meas o.measurableSet σ measurable_fst measurable_snd
      (measurable_snd.add measurable_const),fun _ _ => switch_range ..⟩
  have a := m.both (P:=P) 1 2
  refine ⟨a.integral_prod_right,?_⟩
  unfold massAt dirTotal
  rw [← integral_integral_swap a]
  apply integral_mono_ae a.integral_prod_left (h.dirCost q pd)
  filter_upwards [h.good] with z v
  exact v.switch_integral o q pd.le j zero_le_one w

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
