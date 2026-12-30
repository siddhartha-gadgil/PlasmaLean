/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankBand
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankPay

/-! # One-sided estimates of elapsed time and recorded return mass -/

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

variable {u B C a H δ δ₀ : ℝ}

structure DirBill (P : Measure Kinetic.Book) (A : Set Space) (σ ℓ a B C δ : ℝ) : Prop where
  full : dirTraffic P A σ ≤ C * ℓ^2
  stocked : ℓ^2/B^2 ≤ dirTraffic P A σ - dirLag P A σ 10
  low : Real.sqrt δ / B^2 * (ℓ^2 / Real.sqrt a) ≤ dirTotal P A σ 10 - 10 * dirLag P A σ 10
  high : dirTotal P A σ 10 ≤ 20*C * (ℓ^2 / Real.sqrt a)

theorem ClockData.dir_bill (h : ClockData P A i) (s : |σ| = 1)
    (pb : 0 < B) (e : Roof P A ℓ a C)
    (p : δ ∈ Ioc (0:ℝ) 1) (v : 1 ≤ a * δ)
    (k : ∀ r ∈ Ioc (0:ℝ) δ, DirBand P A σ ℓ a B C r)
    (q : spanCost P A 10 ≤ 20 * lag P A 10) :
    DirBill P A σ ℓ a B C δ := by
  have z : 0 < a := pos_of_mul_pos_left (zero_lt_one.trans_le v) p.1.le
  have j : 1/a ≤ δ := (div_le_iff₀ z).mpr (by rwa [mul_comm])
  refine ⟨(h.dir_traffic_le s).trans e.total,?_,?_,?_⟩

  · have d := (k (1/a) ⟨by positivity,j⟩).lower
    rw [show a*(1/a) = 1 by field_simp,max_self,Real.sqrt_one,div_one] at d
    exact d.trans (sub_le_sub (h.dir_le_traffic s _) le_rfl)
  · have d := (k δ ⟨p.1,le_rfl⟩).lower
    rw [max_eq_right v,Real.sqrt_mul z.le] at d
    refine le_trans ?_ (h.dir_pay s (by linarith [p.2] : δ < 10))
    apply le_trans _ (mul_le_mul_of_nonneg_left d p.1.le)
    have w := Real.sqrt_pos_of_pos p.1
    rw [show Real.sqrt δ / B^2 * (ℓ^2 / Real.sqrt a) =
      (Real.sqrt δ)^2 * (ℓ^2 / B^2 / (Real.sqrt a * Real.sqrt δ)) by
        have s := Real.sqrt_pos_of_pos z; field_simp, Real.sq_sqrt p.1.le]
  · have i := e.high 1 (by norm_num) (by
      rw [mul_one]; exact v.trans (mul_le_of_le_one_right z.le p.2))
    rw [mul_one] at i
    refine (h.dir_total_le s (by norm_num : (0:ℝ) < 10)).trans ?_
    exact q.trans ((mul_le_mul_of_nonneg_left ((h.lag_anti
      (by norm_num : (1:ℝ) ≤ 10)).trans i) (by norm_num : (0:ℝ) ≤ 20)).trans_eq (by ring))

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
