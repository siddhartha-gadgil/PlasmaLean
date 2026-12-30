/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentExponent

/-! # Bounds above and below the logarithmic exponent -/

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

theorem below (u : 0 < p) (l : 1 ≤ a) (j : p < 1/2) :
    unit a p ∈ Icc (1/a^p) ((1+1/((1/2-p)/p))*(1/a^p)) := by
  have x := zero_lt_one.trans_le l
  have w := Real.rpow_pos_of_pos x p
  have r : 0 < (1/2-p)/p := div_pos (sub_pos.mpr j) u
  have m := Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow l u.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr j.le) u.le)
  have o := away u l j.ne
  have b : 0 ≤ (a^p)^((p-1/2)/p) := by positivity
  rw [mem_Icc,mul_one_div,div_le_iff₀ w,le_div_iff₀ w,mul_comm (unit a p),o]
  have e : (p-1/2)/p = -((1/2-p)/p) := by ring
  rw [e] at m b
  rw [e,div_neg,← neg_div]
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr m)) r.le)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [b]) r.le)

theorem above (l : 1 ≤ a) (j : 1/2 < p) :
    unit a p ∈ Icc (1/Real.sqrt a) ((1/((p-1/2)/p))*(1/Real.sqrt a)) := by
  have u : 0 < p := by linarith
  have x := zero_lt_one.trans_le l
  have w := Real.rpow_pos_of_pos x p
  have r : 0 < (p-1/2)/p := div_pos (sub_pos.mpr j) u
  have b : (p-1/2)/p ≤ 1 := (div_le_one u).mpr (by linarith)
  have o := away u l j.ne'
  have g : (a^p)^((p-1/2)/p) = a^p / Real.sqrt a := by
    rw [← Real.rpow_mul x.le,mul_div_cancel₀ _ u.ne',Real.rpow_sub x,Real.sqrt_eq_rpow]
  have m := Real.one_le_rpow (Real.one_le_rpow l u.le) r.le
  rw [g] at o m
  constructor
  · rw [← mul_le_mul_iff_right₀ w,o,mul_one_div]
    exact sub_le_iff_le_add'.mp (le_div_iff₀ r |>.mpr
      (mul_le_of_le_one_right (sub_nonneg.mpr m) b))
  rw [← mul_le_mul_iff_right₀ w,o,mul_left_comm (a^p),mul_one_div]
  rw [one_div ((p-1/2)/p),inv_mul_eq_div,← le_sub_iff_add_le,← sub_div,sub_sub_cancel]
  exact (le_div_iff₀ r).mpr (by simpa only [one_mul] using b)

end Moment

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
