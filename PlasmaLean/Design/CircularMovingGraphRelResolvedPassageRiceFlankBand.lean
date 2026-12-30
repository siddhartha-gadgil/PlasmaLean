/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankReach

/-! # Two-sided one-way bounds down to arbitrarily short delays -/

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


structure DirBand (P : Measure Kinetic.Book) (A : Set Space) (σ ℓ a B C u : ℝ) : Prop where
  lower : ℓ^2 / B^2 / Real.sqrt (max 1 (a*u)) ≤ dirLag P A σ u - dirLag P A σ 10
  upper : dirLag P A σ u ≤ C * ℓ^2 / Real.sqrt (max 1 (a*u))

theorem SplitScale.dir_band (s : SplitScale H C δ₀ B δ)
    (h : ClockData P A i) (m : Roof P A ℓ a C) (sign : |σ| = 1)
    (g : DirOccupied P A σ ℓ a H δ₀) (l : 0 < ℓ) (c : 0 < C)
    (r : u ∈ Ioc (0:ℝ) δ) (v : 1 ≤ a*δ) : DirBand P A σ ℓ a B C u := by
  have p : 0 < a := pos_of_mul_pos_left (zero_lt_one.trans_le v) s.small.1.le
  refine ⟨?_,(h.dir_le sign u).trans (m.upper h ⟨r.1,r.2.trans s.small.2⟩)⟩
  rcases le_total 1 (a*u) with t|t
  · rw [max_eq_right t]
    exact s.dir_reaches h m sign g l c p r t
  have n : 1/a ∈ Ioc (0:ℝ) δ := ⟨by positivity,(div_le_iff₀ p).mpr (by rwa [mul_comm])⟩
  have j : a*(1/a) = 1 := by field_simp
  have i := s.dir_reaches h m sign g l c p n (le_of_eq j.symm)
  rw [j] at i
  rw [max_eq_left t]
  exact i.trans (sub_le_sub (h.dir_anti sign ((le_div_iff₀ p).mpr
    (by rwa [mul_comm]))) le_rfl)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
