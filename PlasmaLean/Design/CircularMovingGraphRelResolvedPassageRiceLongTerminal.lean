/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongMeasure

/-! # The final passage count is the distinct visitor mass -/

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

/-- Exactly one final passage on each visiting history. -/
theorem Good.final_passage (h : Good A i z) (e : Edge A U ℓ) (q : live z ⊆ I) :
    tailCount A 10 z = (reaching U ℓ).indicator (fun _ => (1:ℝ)) z := by
  rw [h.tail_count (by norm_num : (10:ℝ) < 11)]
  by_cases s : z ∈ reaching U ℓ
  · rw [indicator_of_mem s]
    let F := allTimes A z
    have m : F.Nonempty := (h.reached e q).mpr s
    have l : F.filter (fun t => 10 < Capped.delay F 11 t) = {F.max' m} := by
      ext t
      rw [Finset.mem_filter,Finset.mem_singleton,Capped.lt_delay_iff]
      constructor
      · rintro ⟨j,_,k⟩
        apply (Finset.le_max' F _ j).antisymm
        by_contra! n
        have y := k _ (F.max'_mem _) n
        linarith only [y,show 0 ≤ t from (h.mem_all.mp j).1.1,
          show F.max' m ≤ 10 from (h.mem_all.mp (F.max'_mem _)).1.2]
      rintro rfl
      exact ⟨F.max'_mem _,by norm_num,fun _ v n => ((Finset.le_max' F _ v).not_gt n).elim⟩

    change ((F.filter (fun t => 10 < Capped.delay F 11 t)).card : ℝ) = 1
    rw [l,Finset.card_singleton,Nat.cast_one]
  have y := Finset.not_nonempty_iff_eq_empty.mp (mt (h.reached e q).mp s)
  simp [y,s]

theorem ClockData.terminal (h : ClockData P A i) (g : Kinetic.Process D Y i P)
    (e : Edge A U ℓ) (v : NullMeasurableSet (reaching U ℓ) P) :
    lag P A 10 = P.real (reaching U ℓ) := by
  have := g.finite
  have q := integral_congr_ae ((h.good.and (alive_in_pulse g)).mono fun _ b =>
    b.1.final_passage e b.2)
  rw [lag,q,integral_indicator₀ v,setIntegral_const,smul_eq_mul,mul_one]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
