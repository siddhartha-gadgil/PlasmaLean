/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinSampling

/-! # Velocity locality at almost every instant of the joined path -/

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

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}

def Interior (H : Route S) (t : ℝ) :=
  ∀ n, beginAt (entry H n) ≠ t ∧ endAt (entry H n) ≠ t

theorem interior (H : Route S) : ∀ᵐ t ∂volume, Interior H t := by
  have k (z : ℝ) : ∀ᵐ t ∂volume, z ≠ t := by
    rw [ae_iff]
    simp
  exact ae_all_iff.mpr fun _ => (k _).and (k _)

theorem Interior.noJoin (b : Interior H t) : NoJoin H t :=
  fun n _ => (b n).2

theorem Valid.local (q : Valid D y i δ g H) (b : Interior H t)
    {n : ℕ} (k : Active H t n) : trace H =ᶠ[𝓝 t] path (entry H n) := by
  have a := Icc_mem_nhds (k.2.1.lt_of_ne (b _).1) (k.2.2.lt_of_ne (b _).2.symm)
  filter_upwards [a] with r hr
  exact q.agrees k.1 hr

structure Reading (y : SI.System W) (i : Fin 4) (δ : ℝ) (g : Space → Space → ℝ)
    (H : Route S) (t : ℝ) (n : ℕ) : Prop where
  current : Active H t n
  drift : HasDerivAt (trace H)
    (bulk ((y.u i).moment (g (entry H n).1)) (Windows.flow y i (g (entry H n).1))
      (t,trace H t)) t
  marks : ObservationAt (cloud y i (g (entry H n).1)) (t,trace H t) (deriv (trace H) t)
  centre : ‖deriv (trace H) t - (entry H n).1‖ ≤ δ
  accuracy : ∀ᵐ m ∂conditional (cloud y i (g (entry H n).1)) (t,trace H t),
    ‖transportVelocity m - deriv (trace H) t‖ ≤ 2*δ
  observation : ∀ U, sample y i g t U H =
    conditional (cloud y i (g (entry H n).1)) (t,trace H t) (Prod.mk (trace H t) ⁻¹' U)

theorem Valid.read (q : Valid D y i δ g H) (n : ℕ) :
    ∀ᵐ t ∂volume, Active H t n → Reading y i δ g H t n := by
  by_cases l : n < Join.length H
  · have p := q.pieces n l
    refine ((ae_restrict_iff' (p:=fun t => Reading y i δ g H t n)
      (measurableSet_Icc (a:=beginAt (entry H n)) (b:=endAt (entry H n)))).mp ?_).mono
        (fun _ ht u => ht u.2)
    filter_upwards [p.exact.follows,p.marks,p.close.local_velocity,
      ae_restrict_of_ae (interior H),ae_restrict_mem measurableSet_Icc] with t j b k m h
    have w := q.local m ⟨l,h⟩
    refine ⟨⟨l,h⟩,?_,?_,?_,?_,q.sample m.noJoin ⟨l,h⟩⟩
    · rw [w.eq_of_nhds]
      exact j.2.congr_of_eventuallyEq w
    · rw [w.eq_of_nhds,w.deriv_eq]
      exact b
    · rw [w.deriv_eq]
      exact k.1
    rw [w.eq_of_nhds,w.deriv_eq]
    exact k.2
  exact ae_of_all _ fun _ p => False.elim (l p.1)

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
