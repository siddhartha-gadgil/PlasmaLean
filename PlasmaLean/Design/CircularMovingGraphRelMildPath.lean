/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildBase

/-! # Solving the kinetic integral equation by conjugation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : ℝ → ℝ → X →ₗᵢ[ℝ] X} {F : ℝ → X → X}
  {T ρ t s : ℝ} {K : ℝ≥0} {x₀ : X} {f y : ℝ → X}

/-- The Cauchy equation in the moving coordinates. -/
structure Path (F : ℝ → X → X) (x₀ : X) (T : ℝ) (y : ℝ → X) : Prop where
  cont : Continuous y
  equation : ∀ t ∈ Icc 0 T, y t = ODE.picard F 0 x₀ y t

/-- The Cauchy equation in physical coordinates. -/
structure Solves (U : ℝ → ℝ → X →ₗᵢ[ℝ] X) (ρ : ℝ)
    (F : ℝ → X → X) (x₀ : X) (T : ℝ) (f : ℝ → X) : Prop where
  cont : Continuous f
  equation : ∀ t ∈ Icc 0 T, f t = carry U ρ 0 t x₀ +
    ∫ s in (0:ℝ)..t, carry U ρ s t (F s (f s))

omit [NormedSpace ℝ X] in
theorem Gain.int (b : Gain F K T) (x : X) :
    IntegrableOn (fun t => F t x) (Icc 0 T) volume :=
  (b.joint.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc

omit [NormedSpace ℝ X] in
theorem Gain.along (b : Gain F K T) (c : Continuous f) :
    Continuous (fun t => F t (f t)) := b.joint.comp (continuous_id.prodMk c)

omit [NormedSpace ℝ X] in
theorem Gain.strong (b : Gain F K T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), LipschitzWith K (F t) :=
  (ae_restrict_mem measurableSet_Icc).mono b.lip

theorem const_int (K : ℝ≥0) (T : ℝ) :
    IntegrableOn (fun _ => (K : ℝ)) (Icc 0 T) volume :=
  continuous_const.continuousOn.integrableOn_Icc

variable [CompleteSpace X]

theorem path_exists (b : Gain F K T) (p : 0 ≤ T) (x₀ : X) :
    ∃ y, Path F x₀ T y := by
  obtain ⟨f,c,w⟩ := TauCeti.exists_continuousOn_forall_mem_Icc_eq_picard_of_lipschitzWith
    (L := fun _ => K) b.int (const_int K T) b.strong ⟨le_rfl,p⟩ x₀
  let y := fun t => f (projIcc 0 T p t)
  have d : EqOn y f (Icc 0 T) :=
    fun _ h => congrArg f (congrArg Subtype.val (projIcc_of_mem p h))
  refine ⟨y,c.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    (fun t => (projIcc 0 T p t).property),?_⟩
  intro t ht
  rw [d ht,w t ht,ODE.picard_apply,ODE.picard_apply]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  exact congrArg (F s) (d (uIcc_subset_Icc ⟨le_rfl,p⟩ ht hs)).symm

theorem Path.physical (p : Path (moving U ρ F) x₀ T y) (b : Gain F K T)
    (g : Streaming U) : Solves U ρ F x₀ T (fun t => carry U ρ 0 t (y t)) := by
  refine ⟨(g.carry_cont ρ).comp (continuous_const.prodMk (continuous_id.prodMk p.cont)),?_⟩
  intro t h
  have i := ((b.moving g ρ).along p.cont).intervalIntegrable (μ := volume) 0 t
  rw [p.equation t h,ODE.picard_apply,map_add,← (carry U ρ 0 t).intervalIntegral_comp_comm i]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact g.carry_chain ρ s 0 t _

theorem solve (b : Gain F K T) (g : Streaming U) (p : 0 ≤ T) (ρ : ℝ) (x₀ : X) :
    ∃ f, Solves U ρ F x₀ T f := by
  obtain ⟨y,h⟩ := path_exists (b.moving g ρ) p x₀
  exact ⟨_,h.physical b g⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
