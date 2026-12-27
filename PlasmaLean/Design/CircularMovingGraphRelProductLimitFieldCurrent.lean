/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitFieldBalance

/-! # Exhaustion of the stopped interval by strict prefixes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

open Sample

open FieldData

namespace LocalDynamics

variable {A S L r t : ℝ} {m q : Fin 6 → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {Y : Space → MaxwellGroup.Fiber} {b : Space}
    {V V' : MaxwellGroup.State} {J J' : ℝ → MaxwellGroup.State}
    {s : Sensors} {B : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {H : Space → Space} {φ : Weight} {G : Species.Phase → ℝ}

/-- A countable family of strict prefix times reaches every time below
the stop. No convergence at the stopping time is required. -/
theorem prefixes (p : 0 < S) :
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ Ioo 0 S) ∧ ∀ t < S, ∀ᶠ n in atTop, t < a n := by
  have l : S ∈ closure (Ioo 0 S) := (closure_Ioo p.ne).symm ▸ right_mem_Icc.mpr p.le
  obtain ⟨a,d,v⟩ := mem_closure_iff_seq_limit.mp l
  exact ⟨a,d,fun t e => v.eventually (lt_mem_nhds e)⟩

/-- Compatible L² slices on all strict prefixes can be represented by a
single strongly measurable time curve up to the limiting stop. -/
theorem current_patch {K : ℝ → Space → MaxwellGroup.Fiber} (p : 0 < S)
    (u : ∀ A ∈ Ioo 0 S, ∃ U : ℝ → MaxwellGroup.State, IntegrableOn U (Ioc 0 A) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 A), ⇑(U t) =ᵐ[volume] K t) :
    ∃ J : ℝ → MaxwellGroup.State, AEStronglyMeasurable J (volume.restrict (Ioc 0 S)) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 S), ⇑(J t) =ᵐ[volume] K t := by
  obtain ⟨a,d,v⟩ := prefixes p
  choose U j e using fun n => u (a n) (d n)
  let B (n : ℕ) := (Ioc 0 (a n)).indicator (U n)
  let F := fun t => limUnder atTop (fun n => B n t)
  have k : ∀ᵐ t ∂volume.restrict (Ioc 0 S),
      Tendsto (fun n => B n t) atTop (𝓝 (F t)) ∧ ⇑(F t) =ᵐ[volume] K t := by
    have z : ∀ᵐ t ∂volume, t ≠ S := by simp [ae_iff]
    have y := ae_all_iff.mpr (fun n => (ae_restrict_iff' measurableSet_Ioc).mp (e n))
    filter_upwards [ae_restrict_of_ae y,ae_restrict_of_ae z,ae_restrict_mem measurableSet_Ioc]
      with t i l h
    have m := v t (lt_of_le_of_ne h.2 l)
    obtain ⟨n,g⟩ := m.exists
    have b : Tendsto (fun n => B n t) atTop (𝓝 (U n t)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [m] with k w
      unfold B
      rw [indicator_of_mem (show t ∈ Ioc 0 (a k) from ⟨h.1,w.le⟩)]
      exact Lp.ext ((i n ⟨h.1,g.le⟩).trans (i k ⟨h.1,w.le⟩).symm)
    rw [show F t = U n t from b.limUnder_eq]
    exact ⟨b,i n ⟨h.1,g.le⟩⟩
  exact ⟨F,aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => ((j n).integrable_indicator measurableSet_Ioc).aestronglyMeasurable.restrict)
    (k.mono fun _ l => l.1),k.mono fun _ l => l.2⟩

/-- Pointwise bound on the current of the physical phase limit. -/
theorem current_ceiling (h : LocalDynamics s B P m q rate S L g G Y H)
    (pm : ∀ i, 0 < m i) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x,
      ‖sourceMoment m q L g t x‖ ≤ CapLocal.ceiling q s.v.M L := by
  have k : MeasurableSet (Mild.Pulse.slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  have a : ∀ᵐ t ∂volume, t ≠ S := by simp [ae_iff]
  filter_upwards [patch_ae k h.stopped S,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae a]
    with t y l o
  filter_upwards [y] with x j
  have e := j ⟨l.1,lt_of_le_of_ne l.2 o⟩
  let E := CapLocal.slab L
  let f := E.indicator (fun _ => s.v.M * ‖q‖)
  have i : Integrable f Species.μ := (integrable_indicator_iff
    (CapLocal.slab_compact L).measurableSet).mpr
      (integrableOn_const (CapLocal.slab_compact L).measure_lt_top.ne)
  have d : (∫ y, f y ∂Species.μ) = CapLocal.ceiling q s.v.M L := by
    unfold f E
    rw [integral_indicator (CapLocal.slab_compact L).measurableSet,setIntegral_const,smul_eq_mul]
    rfl
  rw [← d]
  apply norm_integral_le_of_norm_le i
  filter_upwards [e.box,e.support] with y u z
  rw [norm_smul]
  by_cases v : y ∈ E
  · rw [show f y = s.v.M * ‖q‖ from indicator_of_mem v _,Real.norm_of_nonneg u.1]
    exact mul_le_mul u.2 (Species.weight_norm m q pm y) (norm_nonneg _) s.v.mp
  rw [show f y = 0 from indicator_of_notMem v _,z (fun q => v ⟨mem_univ _,q⟩)]
  simp

end LocalDynamics

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
