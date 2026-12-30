/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceCapDelay

/-! # Capped return sums as one-sided neighbourhood lengths -/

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

variable {U : Set Space}

variable {s δ : ℝ}

namespace Capped

variable {F : Finset ℝ}

def forward (F : Finset ℝ) (Δ : ℝ) := ⋃ t ∈ F, Ico t (t+Δ)

theorem forward_trim (F : Finset ℝ) (Δ : ℝ) :
    forward F Δ = ⋃ t ∈ F, Ico t (t+delay F Δ t) := by
  ext x
  simp only [forward,mem_iUnion,mem_Ico]
  constructor
  · rintro ⟨t,b,p,g⟩
    let J := F.filter (· ≤ x)
    have q : J.Nonempty := ⟨t,Finset.mem_filter.mpr ⟨b,p⟩⟩
    obtain ⟨m,j⟩ := Finset.mem_filter.mp (J.max'_mem q)
    have u : t ≤ J.max' q := J.le_max' _ (Finset.mem_filter.mpr ⟨b,p⟩)
    refine ⟨J.max' q,m,j,?_⟩
    apply sub_lt_iff_lt_add'.mp
    apply lt_delay_iff.mpr
    refine ⟨by linarith only [g,u],?_⟩
    intro v h l
    have w : x < v := lt_of_not_ge fun a =>
      (J.le_max' v (Finset.mem_filter.mpr ⟨h,a⟩)).not_gt l
    linarith only [w]
  rintro ⟨t,h,q,l⟩
  exact ⟨t,h,q,l.trans_le (add_le_add_right delay_le _)⟩

theorem total_eq_length (F : Finset ℝ) (h : 0 < Δ) :
    total F Δ = volume.real (forward F Δ) := by
  have e : (F : Set ℝ).PairwiseDisjoint (fun t => Ico t (t+delay F Δ t)) := by
    intro t ht u hu n
    apply Set.disjoint_left.mpr
    intro x g j
    rcases lt_or_gt_of_ne n with b|b
    · linarith only [g.2,j.1,delay_le_gap (d:=Δ) hu b]
    linarith only [g.1,j.2,delay_le_gap (d:=Δ) ht b]
  rw [forward_trim,measureReal_biUnion_finset e (fun _ _ => measurableSet_Ico)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Real.volume_real_Ico,add_sub_cancel_left,max_eq_left (delay_pos h).le]

end Capped

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
