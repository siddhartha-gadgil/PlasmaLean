/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentOrder

/-! # The three regimes for the directional delay distribution -/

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

def lower (B C δ p : ℝ) := δ^p*((1/B^2)/C)

def upper (B C δ p : ℝ) := ((10:ℝ)^p/δ^p*(C*B^2))*inflate p

def band (B C δ p a : ℝ) :=
  Icc (lower B C δ p * order p a) (upper B C δ p * order p a)

end Moment

/-- Uniform constants precede both the angular rates and the sampled laws. -/
theorem Directed.prices (h : Directed P A U i ℓ a B C δ Z₀) (u : 0 < p) :
    0 < Moment.lower B C δ p ∧ 0 < Moment.upper B C δ p := by
  have x := h.range.1
  have y := h.upper
  have z := zero_lt_one.trans h.lower
  have := Moment.inflate_pos u
  unfold Moment.lower Moment.upper
  constructor <;> positivity

/-- Positive moments of the return gap in each direction, including both
discarding the terminal gap and charging it ten seconds. -/
theorem Directed.moments (h : Directed P A U i ℓ a B C δ Z₀)
    (s : |σ| = 1) (k : 1 ≤ a*δ) {w : ℝ} (v : w ∈ Icc (0:ℝ) 1) (u : 0 < p) :
    0 < dirTraffic P A σ - w*dirLag P A σ 10 ∧
    dirMoment P A σ w p ∈ Moment.band B C δ p a := by
  have z := h.range.1
  have y := h.upper
  have b := zero_lt_one.trans h.lower
  have o := pos_of_mul_pos_left (zero_lt_one.trans_le k) z.le
  have j := Moment.bounds u (k.trans (mul_le_of_le_one_right o.le h.range.2))
  have r := h.compare s k v u
  refine ⟨(h.means s k v).1,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left j.1 (h.prices u).1.le).trans r.1
  unfold Moment.upper
  rw [mul_assoc]
  exact r.2.trans (mul_le_mul_of_nonneg_left j.2 (by positivity))

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
