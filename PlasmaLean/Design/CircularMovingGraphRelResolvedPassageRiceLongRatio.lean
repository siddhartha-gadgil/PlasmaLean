/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongBill

/-! # Mean measured delay, with or without final passages -/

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

variable {a B C δ : ℝ}

/-- Both denominator conventions are useful. For a finite successor
count only true returns; for census-weighted readings include terminals. -/
private theorem ratio {X n J K S : ℝ}
    (l : 0 < ℓ) (b : 0 < B) (c : 0 < C)
    (p : 0 < S) (j : 0 ≤ J) (k : 0 ≤ K)
    (lo : ℓ^2 / B^2 ≤ n) (hi : n ≤ C*ℓ^2)
    (low : J*(ℓ^2/S) ≤ X) (high : X ≤ K*(ℓ^2/S)) :
    X/n ∈ Icc (J/C/S) (K*B^2/S) := by
  have g : 0 < n := lt_of_lt_of_le (by positivity) lo
  constructor
  · rw [le_div_iff₀ g]
    exact ((mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ J/C/S)).trans_eq
      (show J/C/S*(C*ℓ^2)=J*(ℓ^2/S) by field_simp)).trans low
  rw [div_le_iff₀ g]
  exact high.trans (le_trans (le_of_eq (show K*(ℓ^2/S) =
    K*B^2/S*(ℓ^2/B^2) by field_simp)) (mul_le_mul_of_nonneg_left lo (by positivity)))

/-- At w = 0 keep all passages with delay capped at ten seconds;
at w = 1 discard the last passage of each visiting path. -/
def meanDelay (P : Measure Kinetic.Book) (A : Set Space) (w : ℝ) :=
  (spanCost P A 10 - 10 * (w * lag P A 10)) / (traffic P A - w * lag P A 10)

theorem lag_nonneg (P : Measure Kinetic.Book) (A : Set Space) (r : ℝ) :
    0 ≤ lag P A r :=
  integral_nonneg fun z => by unfold tailCount count; positivity

theorem Bill.normalized (h : Bill P A ℓ a B C δ) (l : 0 < ℓ)
    (b : 0 < B) (c : 0 < C) (p : 0 < a) {w : ℝ} (v : w ∈ Icc (0:ℝ) 1) :
    0 < traffic P A - w * lag P A 10 ∧
    meanDelay P A w ∈ Icc (Real.sqrt δ / B^2/C/Real.sqrt a) (20*C*B^2/Real.sqrt a) := by
  have j := lag_nonneg P A 10
  have f := mul_nonneg v.1 j
  have t := mul_le_of_le_one_left j v.2
  have i := h.stocked.trans (sub_le_sub le_rfl t)

  refine ⟨lt_of_lt_of_le (by positivity) i,?_⟩
  unfold meanDelay
  refine ratio l b c (Real.sqrt_pos_of_pos p) (by positivity) (by positivity)
    i ((sub_le_self _ f).trans h.full) ?_ ?_
  · exact h.low.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left t (by norm_num)))
  exact (sub_le_self _ (mul_nonneg (by norm_num) f)).trans h.high

/-- Fraction exceeding r seconds. At w = 0 this includes the last
passage with infinite delay, at w = 1 it conditions on returning. -/
def tailFraction (P : Measure Kinetic.Book) (A : Set Space) (w r : ℝ) :=
  (lag P A r - w * lag P A 10) / (traffic P A - w * lag P A 10)

theorem Band.normalized {u : ℝ} (h : Band P A ℓ a B C u) (m : Bill P A ℓ a B C δ)
    (g : ClockData P A i) (l : 0 < ℓ) (b : 0 < B) (c : 0 < C)
    (q : u ≤ 10) {w : ℝ} (v : w ∈ Icc (0:ℝ) 1) :
    tailFraction P A w u ∈ Icc
      ((1/B^2)/C/Real.sqrt (max 1 (a*u))) (C*B^2/Real.sqrt (max 1 (a*u))) := by
  have j := lag_nonneg P A 10
  have f := mul_nonneg v.1 j
  have t := mul_le_of_le_one_left j v.2
  have y : 0 < Real.sqrt (max 1 (a*u)) := Real.sqrt_pos_of_pos (lt_max_of_lt_left zero_lt_one)

  unfold tailFraction
  refine ratio l b c y (by positivity) c.le (m.stocked.trans (sub_le_sub le_rfl t))
    ((sub_le_self _ f).trans m.full) ?_ ?_
  · apply le_trans _ (sub_le_sub (le_refl (lag P A u)) t)
    rw [← (g.returned q).2]
    exact (le_of_eq (by ring)).trans h.lower
  exact (sub_le_self _ f).trans (h.upper.trans_eq (by ring))

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
