/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinSnapshotLaw

/-! # Interior times avoid endpoints and almost every snapshot stays on one piece locally -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {p : ℝ × Route S} {n : ℕ}

theorem away_boundary {ρ Q : ℝ → Space → ℝ} {z : Route S → Event} {r : ℝ}
    (m : Measurable z) (j : P.map z = Clock.live D ρ r + Clock.packet D Q 0 10) (t : ℝ) :
    ∀ᵐ H ∂P, (z H).1 = t → t = r := by
  by_cases e : t = r
  · exact ae_of_all _ fun _ _ => e
  have b : (P.map z) ({t} ×ˢ univ) = 0 := by
    rw [j,add_apply,packet_slice,add_zero]
    exact off_live D ρ (measurableSet_singleton _) MeasurableSet.univ
      (show r ∉ ({t} : Set ℝ) from Ne.symm e)
  rw [Measure.map_apply m ((measurableSet_singleton _).prod MeasurableSet.univ)] at b
  have k : ∀ᵐ H ∂P, H ∉ z ⁻¹' ({t} ×ˢ univ) := by
    rw [ae_iff]
    rw [← b]
    congr 1
    ext H
    simp
  exact k.mono fun _ u l => False.elim (u ⟨l,mem_univ _⟩)

structure RegularAt (H : Route S) (t : ℝ) : Prop where
  free : NoJoin H t
  first : Splice.first H = t → t = 0
  last : Splice.last H = t → t = 10

theorem Complete.regularAt (q : Complete h a P) (t : ℝ) :
    ∀ᵐ H ∂P, RegularAt H t := by
  have b := away_boundary (first_meas.prodMk
    (trace_meas.comp (first_meas.prodMk measurable_id))) q.initial t
  have l := away_boundary (last_meas.prodMk
    (trace_meas.comp (last_meas.prodMk measurable_id))) q.terminal t
  filter_upwards [avoid q.resolution q.joined t,b,l] with H m v w
  exact ⟨m,v,w⟩

theorem Valid.nearby (q : Valid D y i δ g H) (b : RegularAt H t) (e : Active H t n) :
    ∀ᶠ r in 𝓝[I] t, Active H r n := by
  have l : ∀ᶠ r in 𝓝[I] t, beginAt (entry H n) ≤ r := by
    rcases e.2.1.eq_or_lt with p|p
    · have u : t = 0 := by
        rw [q.begin e.1] at p
        cases n with
        | zero => exact b.first p
        | succ n => exact False.elim (b.free n e.1 p)
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [p,u]
      exact hr.1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds p)] with _ hr
    exact le_of_lt hr
  have u : ∀ᶠ r in 𝓝[I] t, r ≤ endAt (entry H n) := by
    rcases e.2.2.eq_or_lt with p|p
    · have v : t = 10 := by
        rcases (Nat.succ_le_of_lt e.1).eq_or_lt with w|w
        · apply b.last
          rw [← q.complete,← w]
          exact p.symm
        exact False.elim (b.free n w p.symm)
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [← p,v]
      exact hr.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds p)] with _ hr
    exact le_of_lt hr
  filter_upwards [l,u] with _ hl hu
  exact ⟨e.1,hl,hu⟩

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
