/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewData

/-! # The compact parameter set for all directions and nonnegative rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Skew

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Space →L[ℝ] E} {C : Space →L[ℝ] E × E}
variable {e : Space} {w : E × E} {s t r ρ σ : ℝ}



abbrev Trial (E : Type) := Space × ℝ × ℝ × ℝ × (E × E)

def compactRange (C : Space →L[ℝ] E × E) :=
  C.toLinearMap.range.subtypeL '' closedBall (0:C.toLinearMap.range) 1

theorem compact_range (C : Space →L[ℝ] E × E) : IsCompact (compactRange C) := by
  let : FiniteDimensional ℝ C.toLinearMap.range := LinearMap.finiteDimensional_range _
  let := FiniteDimensional.proper_real C.toLinearMap.range
  exact (isCompact_closedBall _ _).image C.toLinearMap.range.subtypeL.continuous

theorem range_mem : w ∈ compactRange C ↔ w ∈ C.toLinearMap.range ∧ ‖w‖ ≤ 1 := by
  constructor
  · rintro ⟨v,i,rfl⟩
    exact ⟨v.property,mem_closedBall_zero_iff.mp i⟩
  rintro ⟨i,q⟩
  exact ⟨⟨w,i⟩,mem_closedBall_zero_iff.mpr q,rfl⟩

def trials (C : Space →L[ℝ] E × E) : Set (Trial E) :=
  ((sphere (0:Space) 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ compactRange C) ∩
    {z | z.2.2.1 + ‖z.2.2.2.2‖ = 1}) ∩
    {z | z.2.2.2.1 • z.2.2.2.2 = (z.2.2.1*(1-z.2.2.2.1)) • C z.1}

theorem compact_trials (C : Space →L[ℝ] E × E) : IsCompact (trials C) := by
  refine (((isCompact_sphere _ _).prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (compact_range C))))).inter_right ?_).inter_right ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  exact isClosed_eq (by fun_prop) (by fun_prop)

def value (A : Space →L[ℝ] E) (z : Trial E) :=
  ‖z.2.2.1 • A z.1 + blend z.2.1 z.2.2.2.2‖

theorem value_cont (A : Space →L[ℝ] E) : Continuous (value A) := by
  unfold value blend
  fun_prop

theorem value_pos (h : Separated A C) (z : Trial E) (u : z ∈ trials C) : 0 < value A z := by
  obtain ⟨⟨⟨m,i,r,p,y⟩,b⟩,a⟩ := u
  exact norm_pos_iff.mpr (separated_zero h (mem_sphere_zero_iff_norm.mp m)
    (range_mem.mp y).1 i r.1 p b a)

theorem minimum (h : Separated A C) :
    ∃ m > (0:ℝ), ∀ z ∈ trials C, m ≤ value A z := by
  have i : (Layer.axis 0,0,1,1,(0:E × E)) ∈ trials C := by
    have p : (0:E × E) ∈ compactRange C :=
      range_mem.mpr ⟨Submodule.zero_mem _,by simp⟩
    exact ⟨⟨⟨mem_sphere_zero_iff_norm.mpr (Layer.unit_axis _),⟨le_rfl,zero_le_one⟩,
      ⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩,p⟩,by simp⟩,by simp⟩
  obtain ⟨z,p,j⟩ := (compact_trials C).exists_isMinOn ⟨_,i⟩ (value_cont A).continuousOn
  exact ⟨_,value_pos h z p,fun _ e => j e⟩

end Resolved.Onset.Skew

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
