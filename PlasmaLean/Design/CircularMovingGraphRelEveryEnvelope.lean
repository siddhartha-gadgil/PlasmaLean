/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEverySelect

/-! # Phase envelope encoding simultaneous fuel, support and distribution bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

namespace Every

variable {b : Calibrated} {P : Parameters} {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S L R M : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}

def cylinder (R L : ℝ) := closedBall (0:Space) R ×ˢ allSlots L

def densityCap (P : Parameters) (M : ℝ) (i : Fin 6) : ℝ := by
  classical
  exact if i ∈ fuels then min M P.A else M

def envelope (P : Parameters) (M R L : ℝ) :=
  (cylinder R L).indicator (fun z : Phase => densityCap P M z.2.1)

theorem env_meas (P : Parameters) (M R L : ℝ) : Measurable (envelope P M R L) :=
  ((measurable_of_countable (densityCap P M)).comp measurable_snd.fst).indicator
    (measurableSet_closedBall.prod (MeasurableSet.univ.prod measurableSet_closedBall))

theorem env_iff (P : Parameters) (pm : 0 ≤ M) (z : Phase) (v : ℝ) :
    v ∈ Icc 0 (envelope P M R L z) ↔
      v ∈ Icc 0 M ∧ (z.2.1 ∈ fuels → v ∈ Icc 0 P.A) ∧
      (z.2.2 ∉ closedBall 0 L → v = 0) ∧ (z.1 ∉ closedBall 0 R → v = 0) := by
  classical
  by_cases x : z.1 ∈ closedBall 0 R
  · by_cases y : z.2.2 ∈ closedBall 0 L
    · have a : z ∈ cylinder R L := ⟨x,mem_univ _,y⟩
      by_cases j : z.2.1 ∈ fuels <;>
        simp [envelope,a,densityCap,x,y,j,mem_Icc,le_min_iff]
      tauto
    have a : z ∉ cylinder R L := fun t => y t.2.2
    simp [envelope,a,x,y,mem_Icc]
    have := P.hA
    grind
  have a : z ∉ cylinder R L := fun t => x t.1
  simp [envelope,a,x,mem_Icc]
  have := P.hA
  grind

theorem env_zero (P : Parameters) (pm : 0 ≤ M) (z : Phase) :
    0 ≤ envelope P M R L z :=
  ((env_iff P pm z 0).mpr ⟨⟨le_rfl,pm⟩,fun _ => ⟨le_rfl,P.hA⟩,fun _ => rfl,fun _ => rfl⟩).2

theorem env_lp (P : Parameters) (pm : 0 ≤ M) (R L : ℝ) (p : ℝ≥0∞) :
    MemLp (envelope P M R L) p ν := by
  have j : MeasurableSet (cylinder R L) :=
    measurableSet_closedBall.prod (MeasurableSet.univ.prod measurableSet_closedBall)
  have k : ν (cylinder R L) ≠ ⊤ := by
    rw [cylinder,ν,Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne (allSlots_finite L)
  have : IsFiniteMeasure (ν.restrict (cylinder R L)) :=
    ⟨by simpa [j] using k.lt_top⟩
  refine ((memLp_indicator_iff_restrict j.nullMeasurableSet).mpr
    (show MemLp (fun _ => M) p (ν.restrict (cylinder R L)) from memLp_const _)).mono'
    (env_meas ..).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (env_zero P pm _)]
  by_cases a : z ∈ cylinder R L
  · rw [indicator_of_mem a]
    exact ((env_iff P pm z _).mp ⟨env_zero P pm z,le_rfl⟩).1.2
  rw [envelope,indicator_of_notMem a,indicator_of_notMem a]

theorem env_cell (P : Parameters) (pm : 0 ≤ M) (x : Space) :
    Integrable (fun y => envelope P M R L (x,y)) Species.μ := by
  have m : MeasurableSet (allSlots L) := MeasurableSet.univ.prod measurableSet_closedBall
  have c : Integrable ((allSlots L).indicator (fun _ => M)) Species.μ :=
    (integrable_indicator_iff m).mpr (integrableOn_const (allSlots_finite _))
  refine c.mono' (((env_meas ..).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (env_zero P pm _)]
  have h := (env_iff P pm (x,z) _ (R:=R) (L:=L)).mp ⟨env_zero P pm _,le_rfl⟩
  by_cases a : z ∈ allSlots L
  · rw [indicator_of_mem a]
    exact h.1.2
  rw [indicator_of_notMem a,h.2.2.1 (fun y => a ⟨mem_univ _,y⟩)]

end Every

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
