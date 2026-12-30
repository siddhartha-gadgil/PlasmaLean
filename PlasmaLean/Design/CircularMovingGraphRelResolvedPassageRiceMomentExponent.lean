/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentScale

/-! # Power and logarithmic formulas on the three regimes -/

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

theorem exponent_eq (u : 0 < p) : exponent p + 1 = (p-1/2)/p := by
  rw [exponent]
  field_simp
  ring

theorem away (u : 0 < p) (l : 1 ≤ a) (j : p ≠ 1/2) :
    a^p * unit a p = 1 + ((a^p)^((p-1/2)/p)-1) / ((p-1/2)/p) := by
  have m : exponent p ≠ -1 := by
    intro e
    have g := exponent_eq u
    have n := div_ne_zero (sub_ne_zero.mpr j) u.ne'
    exact n (by linarith)
  have k : (0:ℝ) ∉ [[1,a^p]] := by
    rw [uIcc_of_le (Real.one_le_rpow l u.le)]
    exact fun x => not_le_of_gt zero_lt_one x.1
  rw [scaled u l,integral_rpow (Or.inr ⟨m,k⟩),Real.one_rpow,exponent_eq u]

theorem critical (l : 1 ≤ a) :
    unit a (1/2) = (1+(1/2)*Real.log a)/Real.sqrt a := by
  have r := zero_lt_one.trans_le l
  have e : exponent (1/2) = -1 := by norm_num [exponent]
  have k : (0:ℝ) ∉ [[1,a^((1:ℝ)/2)]] := by
    rw [uIcc_of_le (Real.one_le_rpow l (by norm_num : (0:ℝ) ≤ 1/2))]
    exact fun x => not_le_of_gt zero_lt_one x.1
  have q := scaled (by norm_num : (0:ℝ) < 1/2) l
  rw [e] at q
  simp only [Real.rpow_neg_one] at q
  rw [integral_inv k,div_one,Real.log_rpow r] at q
  rw [eq_div_iff (Real.sqrt_pos_of_pos r).ne',mul_comm,Real.sqrt_eq_rpow]
  exact q

end Moment

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
