/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortFatou

/-! # A localized expected cost for repeated drops -/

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

namespace Detector
variable {B E : Set Space} {u : Jet Phase} {g : Phase → ℝ} {n j : ℕ}

/-- Every completed drop is charged at most once, at the cost of the
absolute drift in a slightly wider layer. The same inequality counts
arbitrarily many returns of one trajectory. -/
theorem expected (a : Cuts.Regular D) (p : Process D Y i P) (A : Set Space)
    (q : 0 < Δ) (h : u ∈ tests Y i) (j : admissible D Y i u) :
    ∃ H : Kinetic.Book → ℝ, Integrable H P ∧
      (∀ᵐ z ∂P, ∀ k : ℕ, (∀ᶠ n in atTop, k ≤ count A Δ u.1 n z) → (k : ℝ) ≤ H z) ∧
      (∫ z, H z ∂P) ≤ ∫ s, cost (wide A Δ) u.2.1 s ∂Kinetic.occupied D Y i 0 10 := by
  obtain ⟨c,m,hg⟩ := Maximal.regularity a h
  have l : MeasurableSet (wide A Δ) := isOpen_thickening.measurableSet
  have g := cost_int l hg
  have f := cost_meas l m
  have v := Maximal.along_int p f g
  have d := fair_sum (show MeasurableSet (band A Δ) from isOpen_thickening.measurableSet)
    c.measurable p h
  refine majorant (f:=bill A Δ u) (fun n => v.sub (d n).1) ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds q)] with n y
  constructor
  · filter_upwards [causal p,(p.equation _ h).2,(p.integrable _ m hg).1,
      (p.integrable _ f g).1,norm_test p j] with z k e b i j
    exact compare k y.le e.1 b i fun t q => (j t q).2
  have b : Maximal.gain (cost (wide A Δ) u.2.1) = cost (wide A Δ) u.2.1 :=
    funext fun s => max_eq_left (cost_pos _ _ s)
  have x := Maximal.expectation a p f g
  rw [b] at x
  unfold bill
  rw [integral_sub v (d n).1,(d n).2,sub_zero,x]

end Detector
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
