/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceCapDelay

/-! # The capped sum equals one pulse plus the observed span -/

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

theorem delay_last (h : ∀ s ∈ F, s ≤ t) : delay F d t = d := by
  rcases mem_options.mp (delay_mem (F:=F) (d:=d) (t:=t)) with b|⟨s,i,j,_⟩
  · exact b
  exact (j.not_ge (h s i)).elim

theorem span (n : F.Nonempty) (h : ∀ t ∈ F, t ∈ I) :
    total F 10 = 10 + (F.max' n - F.min' n) := by
  induction F using Finset.induction_on_min with
  | empty => exact (Finset.not_nonempty_empty n).elim
  | insert t F e ih =>
    rw [add_first _ e]
    by_cases z : F.Nonempty
    · have f (u) (p : u ∈ F) := h u (Finset.mem_insert_of_mem p)
      have q : F.min' z - t ≤ 10 :=
        (sub_le_self _ (h _ (Finset.mem_insert_self ..)).1).trans (f _ (F.min'_mem z)).2
      rw [delay_first e z,min_eq_right q,ih z f,Finset.max'_insert _ _ z,
        Finset.min'_insert _ _ z,max_eq_right (e _ (F.max'_mem z)).le,
        min_eq_left (e _ (F.min'_mem z)).le]
      ring
    obtain rfl := Finset.not_nonempty_iff_eq_empty.mp z
    simp [total,delay_last (F:={t}) (t:=t) (by simp)]

theorem interval (n : F.Nonempty) (h : ∀ t ∈ F, t ∈ I) :
    total F 10 ∈ Icc (10:ℝ) 20 := by
  have a := F.min'_le _ (F.max'_mem n)
  rw [span n h,mem_Icc]
  constructor <;> linarith only [a,(h _ (F.max'_mem n)).2,(h _ (F.min'_mem n)).1]

end Capped

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
