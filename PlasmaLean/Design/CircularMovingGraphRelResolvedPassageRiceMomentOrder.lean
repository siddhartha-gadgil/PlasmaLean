/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentBounds

/-! # One order formula through the critical exponent -/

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

namespace Moment

/-- Decay of the pth moment when sampling by passages, with p positive and a≥1. -/
def order (p a : ℝ) :=
  if p < 1/2 then 1/a^p
  else if p = 1/2 then (1+(1/2)*Real.log a)/Real.sqrt a
  else 1/Real.sqrt a

def inflate (p : ℝ) :=
  if p < 1/2 then 1+1/((1/2-p)/p)
  else if p = 1/2 then 1
  else 1/((p-1/2)/p)

theorem inflate_pos (u : 0 < p) : 0 < inflate p := by
  rcases lt_trichotomy p (1/2) with j|j|j
  · rw [inflate,ite_eq_left j]
    have := sub_pos.mpr j
    positivity
  · rw [inflate,ite_eq_right j.not_lt,ite_eq_left j]
    norm_num
  rw [inflate,ite_eq_right j.not_gt,ite_eq_right j.ne']
  have := sub_pos.mpr j
  positivity

theorem order_pos (l : 1 ≤ a) (p : ℝ) : 0 < order p a := by
  have := zero_lt_one.trans_le l
  have := Real.log_nonneg l
  unfold order
  split_ifs <;> positivity

theorem bounds (u : 0 < p) (l : 1 ≤ a) :
    unit a p ∈ Icc (order p a) (inflate p * order p a) := by
  rcases lt_trichotomy p (1/2) with j|j|j
  · rw [order,inflate,ite_eq_left j,ite_eq_left j]
    exact below u l j
  · subst p
    simp only [order,inflate,lt_self_iff_false,ite_false,ite_true,one_mul,critical l]
    exact ⟨le_rfl,le_rfl⟩
  simp only [order,inflate,ite_eq_right j.not_gt,ite_eq_right j.ne']
  exact above l j

end Moment

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
