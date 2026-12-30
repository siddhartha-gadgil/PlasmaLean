/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRicePocketVolume

/-! # A deterministic packing estimate for capped return times -/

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

def centre (Δ : ℝ) (j : ℕ) := 1 + j * (3*Δ)

theorem separation (q : 0 < Δ) {j k : ℕ} (h : j < k)
    (a : |s-centre Δ j| ≤ Δ) (b : |t-centre Δ k| ≤ Δ) : s+Δ ≤ t := by
  have x : (j : ℝ)+1 ≤ k := by exact_mod_cast h
  unfold centre at a b
  linarith only [(abs_le.mp a).2,(abs_le.mp b).1,mul_le_mul_of_nonneg_right x q.le]

theorem packing (q : 0 < Δ) (J : Finset ℕ)
    (p : ∀ j ∈ J, ∃ t ∈ F, |t-centre Δ j| ≤ Δ) :
    J.card * Δ ≤ total F Δ := by
  choose! f a b using p
  have e : (J : Set ℕ).PairwiseDisjoint (fun j => Ico (f j) (f j+Δ)) := by
    intro j m k n l
    apply Set.disjoint_left.mpr
    intro x c d
    rcases lt_or_gt_of_ne l with l|l
    · exact c.2.not_ge ((separation q l (b j m) (b k n)).trans d.1)
    exact d.2.not_ge ((separation q l (b k n) (b j m)).trans c.1)
  have g : (⋃ j ∈ J, Ico (f j) (f j+Δ)) ⊆ forward F Δ :=
    iUnion₂_subset fun j h _ w => mem_iUnion₂.mpr ⟨f j,a j h,w⟩
  rw [total_eq_length F q]
  have ne : volume (forward F Δ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le F (fun t => Ico t (t+Δ)))
    exact ENNReal.sum_ne_top.mpr fun t _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have y := measureReal_mono (μ:=volume) g ne
  rw [measureReal_biUnion_finset e (fun _ _ => measurableSet_Ico)] at y
  simpa only [Real.volume_real_Ico,add_sub_cancel_left,max_eq_left q.le,Finset.sum_const,
    nsmul_eq_mul] using y

end Capped

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
