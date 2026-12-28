/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityQuartic

/-! # A common coloring for an entire continuum of times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts GraphMetric.Dilation
open Bath.Burn.Retain
namespace Balancing


variable {r ε A M p : ℝ}

/-- The sum of the individual Lipschitz constants may grow as fast
as the number of cells. One additional factor of r in the time
resolution suffices for passage from the mesh to all times. -/
def ticks (r : ℝ) := Finset.range (⌊10/r^4⌋₊+1)

def tick (r : ℝ) (n : ℕ) := (n:ℝ)*r^4

theorem ticks_bound (h : r ∈ Ioc (0:ℝ) 1) : (ticks r).card * r^4 ≤ (11:ℝ) := by
  have p := h.1
  have k := (le_div_iff₀ (pow_pos p 4)).mp
    (Nat.floor_le (show 0 ≤ (10:ℝ)/r^4 by positivity))
  rw [ticks,Finset.card_range,Nat.cast_add,Nat.cast_one]
  linarith [pow_le_one₀ h.1.le h.2 (n:=4)]

theorem tick_mem (p : 0 < r) {n : ℕ} (h : n ∈ ticks r) : tick r n ∈ Retain.I := by
  have a : n ≤ ⌊10/r^4⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp h)
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (pow_pos p 4).le,(le_div_iff₀ (pow_pos p 4)).mp
    ((Nat.cast_le.mpr a).trans (Nat.floor_le (by positivity)))⟩

theorem tick_near (p : 0 < r) {t : ℝ} (h : t ∈ Retain.I) :
    ∃ n ∈ ticks r, |t - tick r n| ≤ r^4 := by
  have a := pow_pos p 4
  have b := h.1
  refine ⟨⌊t/r^4⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right h.2 a.le))),?_⟩
  rw [abs_le,tick]
  have k := (le_div_iff₀ a).mp (Nat.floor_le (show 0 ≤ t/r^4 by positivity))
  have l := (div_lt_iff₀ a).mp (Nat.lt_floor_add_one (t/r^4))
  constructor <;> linarith

theorem choose_mesh (N : ℕ) (pM : 0 ≤ M) (e : 0 < ε) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∀ n : ℕ, (n:ℝ)*r^3 ≤ A →
      (N:ℝ)*(ticks r).card * (4*((n:ℝ)*(M*r^3)^2)^2) ≤ (ε/2)^4 ∧
      2*n*M*r^4 ≤ ε/2 := by
  have j : ∀ᶠ r : ℝ in 𝓝[>] 0, (N:ℝ)*11*4*A^2*M^4*r^2 < (ε/2)^4 :=
    (show Continuous (fun r : ℝ => (N:ℝ)*11*4*A^2*M^4*r^2) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using pow_pos (half_pos e) 4))
  have k : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*A*M*r < ε/2 :=
    (show Continuous (fun r : ℝ => 2*A*M*r) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using half_pos e))
  have w : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨r,h,u,v⟩ := (w.and (j.and k)).exists
  have pr := h.1
  refine ⟨r,h,fun n hn => ⟨?_,?_⟩⟩
  · refine le_trans ?_ u.le
    calc
      _ = (N:ℝ)*((ticks r).card*r^4)*4*((n:ℝ)*r^3)^2*M^4*r^2 := by ring
      _ ≤ _ := by gcongr; exact ticks_bound h
  exact le_trans (le_of_eq (by ring : (2:ℝ)*n*M*r^4 = 2*((n:ℝ)*r^3)*M*r))
    (le_trans (by gcongr) v.le)

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
