/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentColumn

/-! # Translating a patch parallel to a planar profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation


open PlanarResponse PlanarResponse.Opening
namespace Transit

variable {κ : ℝ≥0} {ρ h : ℝ} {x n : Space} {q : Plane}


variable {u : Space} {R K z a : ℝ} {F : Space → ℝ}

/-- A patch translated backwards along a unit component of the tangent. -/
def carried (R z h : ℝ) (u : Space) (a : ℝ) : Set Space :=
  (fun x => x + a • u) ⁻¹' patch R z h

theorem carried_compact (R z h : ℝ) (u : Space) (a : ℝ) :
    IsCompact (carried R z h u a) := by
  have e : carried R z h u a = (fun x => x - a • u) '' patch R z h := by
    ext x
    constructor
    · intro hx
      exact ⟨x + a • u, hx, add_sub_cancel_right _ _⟩
    rintro ⟨y,hy,rfl⟩
    simpa only [carried,mem_preimage,sub_add_cancel] using hy
  rw [e]
  exact (patch_compact R z h).image (by fun_prop)

theorem carried_column (e : ⟪u,n⟫ = 0) (R z h a T : ℝ) (G : ℝ × ℝ → ℝ) :
    column T (carried R z h u a) n G = column T (patch R z h) n G := by
  unfold column
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← integral_indicator (carried_compact ..).measurableSet,
    ← integral_indicator (patch_meas ..),← integral_add_right_eq_self
      ((patch R z h).indicator (fun x => G (t,⟪x,n⟫))) (a • u)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases l : x + a • u ∈ patch R z h
  · rw [indicator_of_mem (show x ∈ carried R z h u a from l),indicator_of_mem l]
    simp [inner_add_left,real_inner_smul_left,e]
  rw [indicator_of_notMem (show x ∉ carried R z h u a from l),indicator_of_notMem l]

/-- For any positive half-width fit more than 1/(3h) pairwise disjoint
translates into a ball with a fixed enlargement, including for h large. -/
theorem packing (hu : u 1 = 1) (b : ‖u‖ ≤ K) (p : 0 < h) (R z : ℝ) :
    ∃ (N : ℕ) (s : Fin N → ℝ), 1 ≤ (N:ℝ)*(3*h) ∧
      (∀ i, s i ∈ Icc (0:ℝ) 1) ∧
      Pairwise (fun i j => Disjoint (carried R z h u (s i)) (carried R z h u (s j))) := by
  let N := ⌊1/(3*h)⌋₊ + 1
  let s (i : Fin N) := (i.val:ℝ)*(3*h)
  have small (i : Fin N) : s i ∈ Icc (0:ℝ) 1 := by
    refine ⟨by unfold s; positivity,(le_div_iff₀ (by positivity : 0 < 3*h)).mp ?_⟩
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (by positivity))
  refine ⟨N,s,?_,small,?_⟩
  · apply ((div_le_iff₀ (by positivity : 0 < 3*h)).mp ?_)
    unfold N
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have sep (i j : Fin N) (l : i < j) : s i + 2*h < s j := by
    have a : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from l)
    unfold s
    nlinarith
  intro i j ne
  rw [disjoint_left]
  intro x l r
  have a := (support_shift hu b (small i) (show x + s i • u ∈ patch R z h from l)).2
  have c := (support_shift hu b (small j) (show x + s j • u ∈ patch R z h from r)).2
  rcases lt_or_gt_of_ne ne with t|t
  · linarith [sep _ _ t,a.2,c.1,a.1,c.2]
  · linarith [sep _ _ t,a.2,c.1,a.1,c.2]

end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
