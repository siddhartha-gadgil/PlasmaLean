/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankRecover

/-! # A recorded long gap lower bound for an individual sign -/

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

def DirOccupied (P : Measure Kinetic.Book) (A : Set Space) (σ ℓ a H δ₀ : ℝ) : Prop :=
  ∀ u ∈ Ioc (0:ℝ) δ₀, 1 ≤ a*u →
    H * ℓ^2 * Real.sqrt u / Real.sqrt a ≤ dirTotal P A σ u

theorem SplitScale.dir_reaches (s : SplitScale H C δ₀ B δ)
    (h : ClockData P A i) (m : Roof P A ℓ a C) (sign : |σ| = 1)
    (g : DirOccupied P A σ ℓ a H δ₀)
    (l : 0 < ℓ) (c : 0 < C) (p : 0 < a) (r : u ∈ Ioc (0:ℝ) δ) (v : 1 ≤ a*u) :
    ℓ^2 / B^2 / Real.sqrt (a*u) ≤ dirLag P A σ u - dirLag P A σ 10 := by
  have k := r.1
  have j := s.step
  have b : 0 < B := zero_lt_one.trans j
  have f : u < B^2*u := lt_mul_of_one_lt_left k (one_lt_pow₀ j (by decide))
  have w : B^2 * u ∈ Ioc (0:ℝ) δ₀ := ⟨k.trans f,
    (mul_le_mul_of_nonneg_left r.2 (sq_nonneg _)).trans s.inside⟩
  have d : u ∈ Ioc (0:ℝ) 1 := ⟨k,r.2.trans s.small.2⟩
  have x : B^2 * C * Real.sqrt u ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt r.2) (by positivity)).trans s.absorbs_last
  have q := g _ w (v.trans (mul_le_mul_of_nonneg_left f.le p.le))
  have y : (4*C+2)*(ℓ^2 / Real.sqrt a) * Real.sqrt u ≤ dirTotal P A σ (B^2*u) := by
    refine le_trans ?_ q
    rw [Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq b.le]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s.absorbs
      (by positivity : 0 ≤ ℓ^2 / Real.sqrt a)) (Real.sqrt_nonneg u)).trans_eq (by ring)
  have t := h.dir_recover sign c (by positivity) (m.scaled h p c) j d x y
  rw [Real.sqrt_mul p.le]
  exact le_trans (le_of_eq (by ring)) t

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
