/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipBalanced

/-! # Both orientations have exactly half of the side-change mass at each fixed lag -/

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

theorem switch_meas {E : Type*} [MeasurableSpace E] {f : E → Kinetic.Book} {g h : E → ℝ}
    (m : MeasurableSet A) (σ : ℝ) (a : Measurable f) (b : Measurable g) (c : Measurable h) :
    Measurable (fun e => switchSide A σ (g e) (h e) (f e)) := by
  have j : MeasurableSet {e | particlePosition (f e) (g e) ∈ A} :=
    m.preimage (recovered_meas.comp (a.prodMk b)).snd.fst
  have k : MeasurableSet {e | particlePosition (f e) (h e) ∈ A} :=
    m.preimage (recovered_meas.comp (a.prodMk c)).snd.fst
  exact Measurable.ite (((MeasurableSet.const _).inter (j.inter k.compl)).union
    ((MeasurableSet.const _).inter (j.compl.inter k))) measurable_const measurable_const

theorem switch_range (A : Set Space) (σ a t : ℝ) (z : Kinetic.Book) :
    switchSide A σ a t z ∈ Icc (0:ℝ) 1 := by
  unfold switchSide
  split <;> simp

theorem switch_int [IsFiniteMeasure P] (m : MeasurableSet A) (σ a t : ℝ) :
    Integrable (switchSide A σ a t) P :=
  Integrable.of_bound (switch_meas m σ measurable_id measurable_const
    measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (switch_range _ _ _ _ _).1]
      exact (switch_range _ _ _ _ _).2)

theorem side_int [IsFiniteMeasure P] (m : MeasurableSet A) (t : ℝ) :
    Integrable (fun z => side A z t) P :=
  Integrable.of_bound (side_meas m t).aestronglyMeasurable 1 (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (side_range _ _ _).1]
    exact (side_range _ _ _).2)

theorem mismatch_eq (s : |σ| = 1) (A : Set Space) (a t : ℝ) (z : Kinetic.Book) :
    |side A z t-side A z a| =
      2*switchSide A σ a t z + σ*(side A z t-side A z a) := by
  by_cases i : particlePosition z a ∈ A <;> by_cases j : particlePosition z t ∈ A <;>
    rcases abs_eq (show (0:ℝ) ≤ 1 by norm_num) |>.mp s with rfl|rfl <;>
      norm_num [side,switchSide,i,j]

theorem mismatch_mean (h : d.Preserved y r.cells) (reg : Cuts.Regular D)
    (p : Process D r.system i P) (ab : a₀ ≤ b₀)
    (a : Cuts.Regular A) (o : IsOpen A) (k : Bornology.IsBounded A)
    (q : closure A ⊆ protectedSI v W w Λ) (e : |σ| = 1) :
    (∫ z, |side A z b₀-side A z a₀| ∂P) =
      2 * ∫ z, switchSide A σ a₀ b₀ z ∂P := by
  have := p.finite
  simp_rw [mismatch_eq e]
  have u := (side_int (P:=P) o.measurableSet b₀).sub' (side_int o.measurableSet a₀)
  rw [integral_add ((switch_int o.measurableSet σ a₀ b₀).const_mul _) (u.const_mul _),
    integral_const_mul,integral_const_mul,side_balance h reg p ab a o k q,mul_zero,add_zero]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
