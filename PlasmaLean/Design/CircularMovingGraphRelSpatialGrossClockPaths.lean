/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockEnvelope

/-! # Compact space of ordered histories -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


abbrev Time := ↥I

def paths (K : Set (ℝ × Space)) : Set (Time → ℝ × Space) :=
  {γ | (∀ t, γ t ∈ K) ∧ ∀ i j, i ≤ j → Before (γ i) (γ j)}

theorem constant {z} (e : z ∈ K) : (fun _ : Time => z) ∈ paths K :=
  ⟨fun _ => e,fun _ _ _ => refl z⟩

theorem compact_paths (c : IsCompact K) : IsCompact (paths K) := by
  have eq : paths K = (Set.pi (univ : Set Time) (fun _ => K)) ∩
      ⋂ (i : Time) (j : Time), ⋂ (_ : i ≤ j), {γ | Before (γ i) (γ j)} := by
    ext γ
    simp only [paths,mem_inter_iff,mem_ofPred_eq,Set.mem_pi,mem_univ,forall_const,mem_iInter]
  rw [eq]
  refine (isCompact_univ_pi (fun _ => c)).inter_right (isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  apply isClosed_le <;> fun_prop

def atTime (K : Set (ℝ × Space)) (t : Time) : C(↥(paths K),ℝ × Space) :=
  ⟨fun γ => γ.val t,(continuous_apply t).comp continuous_subtypeVal⟩

theorem atTime_mem (t : Time) (γ : ↥(paths K)) : atTime K t γ ∈ K :=
  γ.property.1 t

/-- Freeze a prescribed future state after the last retained time. -/
theorem append (γ : ↥(paths K)) (s : Time) (hy : y ∈ K) (h : Before (γ.val s) y) :
    ∃ w : ↥(paths K), (∀ i, i ≤ s → w.val i = γ.val i) ∧ (∀ i, s < i → w.val i = y) := by
  let w (i : Time) := if i ≤ s then γ.val i else y
  have k : w ∈ paths K := by
    constructor
    · intro t
      unfold w
      split
      · exact γ.property.1 _
      exact hy
    intro i j l
    by_cases e : j ≤ s
    · rw [show w i = γ.val i from ite_eq_left (l.trans e),show w j = γ.val j from ite_eq_left e]
      exact γ.property.2 i j l
    rw [show w j = y from ite_eq_right e]
    by_cases a : i ≤ s
    · rw [show w i = γ.val i from ite_eq_left a]
      exact (γ.property.2 i s a).trans h
    rw [show w i = y from ite_eq_right a]
    exact refl _
  exact ⟨⟨w,k⟩,fun _ e => ite_eq_left e,fun _ e => ite_eq_right e.not_ge⟩

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
