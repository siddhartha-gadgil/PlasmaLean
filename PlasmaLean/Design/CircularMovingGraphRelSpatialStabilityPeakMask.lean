/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakReach

/-! # A contractive projection detecting spatially varying momentum tails -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace PathCap

variable {v : ℝ≥0} {T t s P W L : ℝ} {D H : Flight.Field}
    {γ : ℝ → Space} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {ρ δ M N : ℝ} {G : ℝ → Cell → Cell} {rate : Fin 6 → ℝ → ℝ}
    {x₀ : Total} {f : ℝ → Total}


/-- A projection onto the portion outside the space-dependent cutoff. -/
structure Mask (R : Space → ℝ) where
  project : Total →L[ℝ] Total
  small : ∀ u, ‖project u‖ ≤ ‖u‖
  erase : ∀ u, Supported R u → project u = 0
  clip : ∀ u, Supported R (u - project u)

theorem mask (R : Space → ℝ) (b : Measurable R) : Nonempty (Mask R) := by
  let S := {z : Phase | R z.1 < ‖z.2.2‖}
  have m : MeasurableSet S := measurableSet_lt (b.comp measurable_fst) measurable_snd.snd.norm
  let cut (u : Total) := ((Lp.memLp u).indicator m.nullMeasurableSet).toLp _
  have j (u : Total) : ⇑(cut u) =ᵐ[Species.ν] S.indicator (⇑u) := MemLp.coeFn_toLp _
  let A : Total →ₗ[ℝ] Total := {
    toFun := cut
    map_add' := by
      intro u w
      apply Lp.ext
      filter_upwards [j (u+w),j u,j w,Lp.coeFn_add u w,Lp.coeFn_add (cut u) (cut w)]
        with x b c d f g
      rw [b,g,Pi.add_apply,c,d]
      by_cases h : x ∈ S <;> simp only [indicator,h,ite_true,ite_false,f,Pi.add_apply,add_zero]
    map_smul' := by
      intro r u
      apply Lp.ext
      filter_upwards [j (r • u),j u,Lp.coeFn_smul r u,Lp.coeFn_smul r (cut u)]
        with x b c f g
      rw [b,RingHom.id_apply,g,Pi.smul_apply,c]
      by_cases h : x ∈ S <;> simp [h,f] }
  have small (u : Total) : ‖cut u‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [j u] with z h
    rw [h]
    by_cases k : z ∈ S <;> simp [k]
  refine ⟨A.mkContinuous 1 (fun u => (small u).trans_eq (one_mul _).symm),small,?_,?_⟩
  · intro u h
    change cut u = 0
    apply Lp.ext
    filter_upwards [j u,h,Lp.coeFn_zero ℝ 1 Species.ν] with z a h e
    rw [a,e]
    by_cases l : z ∈ S
    · rw [indicator_of_mem l,h (by rw [mem_closedBall_zero_iff]; exact not_le.mpr l)]; rfl
    rw [indicator_of_notMem l]; rfl
  intro u
  change Supported R (u - cut u)
  filter_upwards [j u,Lp.coeFn_sub u (cut u)] with z a h l
  rw [mem_closedBall_zero_iff,not_le] at l
  rw [h,Pi.sub_apply,a,indicator_of_mem (show z ∈ S from l),sub_self]

theorem Mask.vanishes {R : Space → ℝ} (b : Mask R) {u : Total}
    (h : ‖b.project u‖ ≤ 0) : Supported R u := by
  have j := b.clip u
  rwa [norm_le_zero_iff.mp h,sub_zero] at j

theorem Mask.lip {R S : Space → ℝ} (a : Mask R) (b : Mask S)
    {F : Total → Total} {K : ℝ≥0} (h : LipschitzWith K F)
    (f : ∀ u, Supported R u → Supported S (F u)) (u : Total) :
    ‖b.project (F u)‖ ≤ (K:ℝ)*‖a.project u‖ := by
  have e := b.erase _ (f _ (a.clip u))
  have z := b.small (F u - F (u - a.project u))
  rw [map_sub,e,sub_zero] at z
  have w := h.dist_le_mul u (u - a.project u)
  rw [dist_eq_norm,dist_eq_norm,sub_sub_cancel] at w
  exact z.trans w

end PathCap
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
