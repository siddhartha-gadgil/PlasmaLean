/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateFinal

/-! # Delay to the next event with an explicit terminal charge -/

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

namespace Capped

variable {F : Finset ℝ} {r d t u : ℝ}

def options (F : Finset ℝ) (d t : ℝ) : Finset ℝ :=
  insert d ((F.filter (t < ·)).image (fun u => u-t))

theorem mem_options : r ∈ options F d t ↔ r = d ∨ ∃ u ∈ F, t < u ∧ u-t = r := by
  simp only [options,Finset.mem_insert,Finset.mem_image,Finset.mem_filter]
  grind

/-- Delay to the earliest strictly later element, capped at d. A
last encounter is assigned d. -/
def delay (F : Finset ℝ) (d t : ℝ) : ℝ :=
  (options F d t).min' ⟨d,Finset.mem_insert_self ..⟩

theorem delay_mem : delay F d t ∈ options F d t :=
  Finset.min'_mem _ _

theorem delay_le : delay F d t ≤ d :=
  Finset.min'_le _ _ (Finset.mem_insert_self ..)

theorem delay_le_gap (h : u ∈ F) (p : t < u) : delay F d t ≤ u-t :=
  Finset.min'_le _ _ (mem_options.mpr (.inr ⟨u,h,p,rfl⟩))

theorem lt_delay_iff : r < delay F d t ↔ r < d ∧ ∀ u ∈ F, t < u → t+r < u := by
  constructor
  · exact fun a => ⟨a.trans_le delay_le,fun u h g => by
      linarith only [a.trans_le (delay_le_gap h g)]⟩
  rintro ⟨a,k⟩
  rcases mem_options.mp (delay_mem (F:=F) (d:=d) (t:=t)) with b|⟨s,h,v,c⟩
  · exact b.symm ▸ a
  linarith only [k s h v,c]

theorem delay_pos (h : 0 < d) : 0 < delay F d t :=
  lt_delay_iff.mpr ⟨h,fun _ _ e => by simpa only [add_zero] using e⟩

theorem delay_first (t₀ : ∀ s ∈ F, t < s) (n : F.Nonempty) :
    delay (insert t F) d t = min d (F.min' n - t) := by
  apply le_antisymm
  · exact le_min delay_le (delay_le_gap (Finset.mem_insert_of_mem (F.min'_mem n))
      (t₀ _ (F.min'_mem n)))
  rcases mem_options.mp (delay_mem (F:=insert t F) (d:=d) (t:=t)) with h|⟨s,h,v,c⟩
  · rw [h]
    exact min_le_left _ _
  have i : s ∈ F := (Finset.mem_insert.mp h).resolve_left (ne_of_gt v)
  exact (min_le_right _ _).trans ((sub_le_sub_right (F.min'_le s i) t).trans_eq c)

theorem delay_insert (h : u ≤ t) : delay (insert u F) d t = delay F d t := by
  have e : options (insert u F) d t = options F d t := by
    ext s
    simp only [mem_options,Finset.mem_insert]
    grind
  unfold delay
  congr

def total (F : Finset ℝ) (d : ℝ) := ∑ t ∈ F, delay F d t

theorem add_first (d : ℝ) (t₀ : ∀ s ∈ F, t < s) :
    total (insert t F) d = delay (insert t F) d t + total F d := by
  have n : t ∉ F := fun g => (t₀ t g).false
  rw [total,total,Finset.sum_insert n]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun s h => delay_insert (t₀ s h).le)

end Capped

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
