/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastEntropy

/-! # A bounded monotone high-momentum test and its level sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

/-- Smooth radial switch from zero at P to one by P + 1. -/
def shape (P r : ℝ) := Real.smoothTransition (r^2-P^2)

def cut (P : ℝ) (z : Phase) := shape P ‖z.2.2‖

theorem cut_cont (P : ℝ) : Continuous (cut P) :=
  Real.smoothTransition.continuous.comp (by fun_prop : Continuous
    (fun z : Phase => ‖z.2.2‖^2-P^2))

theorem cut_mem (P : ℝ) (z : Phase) : cut P z ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

variable {P r t : ℝ}

theorem shape_one (p : 0 ≤ P) (a : P+1 ≤ r) : shape P r = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

theorem cut_off (z : Phase) (e : ‖z.2.2‖ ≤ P) : cut P z = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) e 2))

/-- Every nontrivial superlevel set of the switch is an exterior ball at a
radius where the source reach estimate applies. -/
theorem level_set (p : 0 ≤ P) (h : t ∈ Ioo (0:ℝ) 1) :
    ∃ r ≥ P, ∀ z : Phase, t < cut P z ↔ r < ‖z.2.2‖ := by
  let X := (Icc (0:ℝ) (P+1)) ∩ {r | shape P r ≤ t}
  have m : P ∈ X := by
    exact ⟨⟨p,by linarith⟩,show shape P P ≤ t by simpa [shape] using h.1.le⟩
  have c : Continuous (shape P) :=
    Real.smoothTransition.continuous.comp (by fun_prop : Continuous (fun x : ℝ => x^2-P^2))
  have cp : IsCompact X := isCompact_Icc.inter_right (isClosed_le c continuous_const)
  obtain ⟨r,hr,j⟩ := cp.exists_isMaxOn ⟨P,m⟩ continuous_id.continuousOn
  refine ⟨r,j m,fun z => ?_⟩
  change t < shape P ‖z.2.2‖ ↔ _
  rw [← not_le,← not_le]
  apply not_congr
  constructor
  · intro e
    refine j (show ‖z.2.2‖ ∈ X from ⟨⟨norm_nonneg _,?_⟩,e⟩)
    by_contra! large
    rw [shape_one p large.le] at e
    exact h.2.not_ge e
  · intro e
    refine le_trans ?_ hr.2
    exact Real.smoothTransition.monotone
      (sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) e 2) le_rfl)


end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
