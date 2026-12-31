/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallArrivalDetect

/-! # Lifetime visits to a closed spatial target -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallArrival
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open TopologicalSpace Bath.Burn.Retain
variable {U : Set Space} {Q : Measure Book} {t : ℝ}

/-- Physical times in the active part of a thermal record. The endpoints
count, so a record born on the target is included. -/
def visits (U : Set Space) (z : Book) : Set ℝ :=
  {t | t ∈ I ∧ t ∈ Icc (z first).1 (z last).1 ∧ particlePosition z t ∈ U}

def visitors (U : Set Space) : Set Book := {z | (visits U z).Nonempty}

theorem compact_visits {z : Book} (o : IsClosed U) (c : ContinuousOn (travel z) I) :
    IsCompact (visits U z) := by
  have j : ContinuousOn (particlePosition z) I := c.snd.fst
  have h : IsClosed (I ∩ particlePosition z ⁻¹' U) :=
    j.preimage_isClosed_of_isClosed isClosed_Icc o
  have e : visits U z = (I ∩ particlePosition z ⁻¹' U) ∩ Icc (z first).1 (z last).1 := by
    ext
    simp only [visits, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    tauto
  rw [e]
  exact isCompact_Icc.inter_left h

theorem observed_before (q : Process D y i Q) (o : IsClosed U) (t : ℝ) :
    NullMeasurableSet {z | ∃ a ∈ visits U z, a ≤ t} Q := by
  let Z := ℝ × ℝ × ℝ × Space
  let A : Set Z := {u | u.1 ∈ Icc u.2.1 u.2.2.1 ∧ u.2.2.2 ∈ U ∧ u.1 ≤ t}
  let f : Book → ℝ → Z := fun z a =>
    (a, (z first).1, (z last).1, particlePosition z a)
  have ca : IsClosed A := by
    have u : Continuous (fun a : Z => a.1) := continuous_fst
    have l : Continuous (fun a : Z => a.2.1) := continuous_snd.fst
    have r : Continuous (fun a : Z => a.2.2.1) := continuous_snd.snd.fst
    have v : Continuous (fun a : Z => a.2.2.2) := continuous_snd.snd.snd
    exact ((isClosed_le l u).inter (isClosed_le u r)).inter
      ((o.preimage v).inter (isClosed_le u (continuous_const (y := t))))
  have m (a : ℝ) : Measurable (fun z => f z a) :=
    measurable_const.prodMk ((measurable_pi_apply first).fst.prodMk
      ((measurable_pi_apply last).fst.prodMk
        (recovered_meas.comp measurable_prodMk_right).snd.fst))
  have c : ∀ᵐ z ∂Q, ContinuousOn (f z) I := by
    filter_upwards [q.histories] with z j
    exact continuousOn_id.prodMk (continuousOn_const.prodMk
      (continuousOn_const.prodMk j.1.snd.fst))
  refine (hit_meas f m c ca).congr (ae_of_all _ fun z => ?_)
  simp only [visits, f, A, mem_ofPred_eq]
  grind

end WallArrival
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
