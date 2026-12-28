/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCount

/-! # Finite endpoint budgets without prescribed interior atoms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}

theorem Basic.ends_finite (p : Basic D y i h μ) :
    IsFiniteMeasure (endpoints D y i h) := by
  have := p.finite
  rw [endpoints,← p.starts,← p.ends]
  infer_instance

theorem endpoints_singleton (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ)
    (l : t ∈ Ioo (0 : ℝ) 10) : endpoints D y i h {t} = 0 := by
  have z : (Prod.fst ⁻¹' ({t} : Set ℝ) : Set (ℝ × Space)) = {t} ×ˢ univ := by
    ext
    simp
  have m := measurableSet_singleton t
  have f : (0 : ℝ) ∉ ({t} : Set ℝ) := l.1.ne
  have g : (10 : ℝ) ∉ ({t} : Set ℝ) := l.2.ne'
  rw [endpoints,add_apply,Measure.map_apply measurable_fst m,
    Measure.map_apply measurable_fst m,z,Splice.starts,Splice.ends,add_apply,add_apply,
    off_live _ _ m MeasurableSet.univ f,off_live _ _ m MeasurableSet.univ g,
    packet_slice,packet_slice,zero_add,zero_add]

/-- The time projection of the endpoints across a single generation,
with multiplicities, independent of the total number of generations. -/
def timing (a : Schedule) (D : Set Space) (y : SI.System W) (i : Fin 4) :
    ℕ → ℕ → (Space → ℝ) → Measure ℝ
  | 0, j, h => ∑ v : a.centers j, endpoints D y i (child a i j h v)
  | k+1, j, h => ∑ v : a.centers j, timing a D y i k (j+1) (child a i j h v)

theorem timing_singleton (a : Schedule) (D : Set Space) (y : SI.System W)
    (i : Fin 4) (h : Space → ℝ) (k j : ℕ) (l : t ∈ Ioo (0 : ℝ) 10) :
    timing a D y i k j h {t} = 0 := by
  induction k generalizing j h with
  | zero =>
    rw [timing,sum_apply]
    exact Finset.sum_eq_zero fun _ _ => endpoints_singleton D y i _ l
  | succ k ih =>
    rw [timing,sum_apply]
    exact Finset.sum_eq_zero fun _ _ => ih _ _

theorem timing_finite (a : Schedule) (l : Enclosed D y i)
    (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) (k j : ℕ) :
    IsFiniteMeasure (timing a D y i k j h) := by
  induction k generalizing j h with
  | zero =>
    have z : Windows.Resolution i (a.radius j) (a.centers j) h (child a i j h) :=
      (a.covers j).resolve (a.positive j) i m b
    have (v : a.centers j) : IsFiniteMeasure (endpoints D y i (child a i j h v)) := by
      obtain ⟨_,r⟩ := leaf l (z.smooth v v.property) (z.nonneg v v.property)
      exact r.ends_finite
    rw [timing]
    infer_instance
  | succ k ih =>
    have z : Windows.Resolution i (a.radius j) (a.centers j) h (child a i j h) :=
      (a.covers j).resolve (a.positive j) i m b
    have (v : a.centers j) := ih (z.smooth v v.property) (z.nonneg v v.property) (j+1)
    rw [timing]
    infer_instance


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
