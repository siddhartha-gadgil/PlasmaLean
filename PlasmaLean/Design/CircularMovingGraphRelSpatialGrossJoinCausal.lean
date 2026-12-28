/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinPulse

/-! # The causal spatial conditions form a closed set of codes -/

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

theorem left_cont : Continuous (left (S:=S)) :=
  continuous_snd.fst.prodMk (eval_cont.comp (continuous_snd.fst.prodMk continuous_id))

theorem right_cont : Continuous (right (S:=S)) :=
  continuous_snd.snd.fst.prodMk
    (eval_cont.comp (continuous_snd.snd.fst.prodMk continuous_id))

theorem path_at {f : Piece S → ℝ} (b : Continuous f) :
    Continuous (fun u => path u (f u)) := eval_cont.comp (b.prodMk continuous_id)

def causal (D : Set Space) (u : Piece S) :=
  beginAt u ∈ I ∧ endAt u ∈ I ∧ beginAt u ≤ endAt u ∧
  (∀ t, path u t ∈ closure D) ∧
  (∀ s t : ℝ, s ≤ t → dist (path u s) (path u t) ≤ SI.light * (t-s)) ∧
  (∀ s, path u (min s (beginAt u)) = path u (beginAt u)) ∧
  ∀ t, path u (max t (endAt u)) = path u (endAt u)

theorem causal_iff : causal D u ↔ Trajectory D (beginAt u) (endAt u) (path u) := by
  constructor
  · rintro ⟨b,f,l,h,m,w,r⟩
    exact ⟨b,f,l,h,m,fun s k => (min_eq_left k) ▸ w s,fun t k => (max_eq_left k) ▸ r t⟩
  intro q
  exact ⟨q.first,q.last,q.order,q.stays,q.speed,
    fun s => q.waiting _ (min_le_right _ _),fun t => q.removed _ (le_max_right _ _)⟩

theorem closed_all {X : Type} [TopologicalSpace X] {ι : Sort*}
    {q : ι → X → Prop} (b : ∀ j, IsClosed {x | q j x}) : IsClosed {x | ∀ j, q j x} := by
  rw [ofPred_forall]
  exact isClosed_iInter b

theorem closed_and {X : Type} [TopologicalSpace X] {p q : X → Prop}
    (a : IsClosed {x | p x}) (b : IsClosed {x | q x}) : IsClosed {x | p x ∧ q x} :=
  a.inter b

theorem causal_closed : IsClosed {u : Piece S | causal D u} := by
  have a : Continuous (beginAt (S:=S)) := continuous_snd.fst
  have b : Continuous (endAt (S:=S)) := continuous_snd.snd.fst
  unfold causal
  refine closed_and (isClosed_Icc.preimage a) (closed_and (isClosed_Icc.preimage b)
    (closed_and (isClosed_le a b) (closed_and ?_ (closed_and ?_ (closed_and ?_ ?_)))))
  · exact closed_all fun _ => isClosed_closure.preimage (path_at continuous_const)
  · exact closed_all fun _ => closed_all fun _ => closed_all fun _ =>
      isClosed_le ((path_at continuous_const).dist (path_at continuous_const)) continuous_const
  · exact closed_all fun _ => isClosed_eq (path_at (continuous_const.min a)) (path_at a)
  exact closed_all fun _ => isClosed_eq (path_at (continuous_const.max b)) (path_at b)

theorem pool_motion : ∀ᵐ u ∂poolLaw a, Trajectory D (beginAt u) (endAt u) (path u) :=
  (pool_ae (causal_closed (D:=D)).measurableSet
    (a:=a) (fun v => ae_of_all _ (fun z => causal_iff.mpr
      ((a v).lift.paths.motion z)))).mono fun _ q => causal_iff.mp q

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
