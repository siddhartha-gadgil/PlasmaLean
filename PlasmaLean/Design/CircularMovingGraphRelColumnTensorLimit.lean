/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorTransport
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitAbsolute

/-! # Spacetime integral of the angular term -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

open Pulse.Sample
variable {S L C A : ℝ} {P : Parameters} {s : Rel.Transfer.Sensors}
    {rate : Fin 6 → ℝ → ℝ} {f : Species.Momentum → ℝ} {ψ : ℝ × Space → ℝ}
    {τ : ℕ → ℝ} {v : ℕ → ℝ → Total} {z : ℕ → ℕ} {c : ℕ → Space}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}

theorem region_strip {φ : Pulse.Weight} (a : Pulse.Test φ)
    (j : Spacetime → ℝ) (h : IntegrableOn j (region A φ))
    (off : ∀ t ∈ Ioo 0 A, ∀ x, WithLp.toLp 2 (t,x) ∉ region A φ →
      j (WithLp.toLp 2 (t,x)) = 0) :
    Integrable (fun u => j (WithLp.toLp 2 u)) (strip A) ∧
    (∫ x in region A φ, j x) = ∫ u, j (WithLp.toLp 2 u) ∂strip A := by
  let D := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph
  have mp : MeasurePreserving D volume volume := WithLp.volume_preserving_toLp ℝ Space
  have m := (region_bounds a A).1
  have i := (integrable_indicator_iff m).mpr h
  have k := (mp.integrable_comp i.aestronglyMeasurable).mpr i
  have e : strip A = volume.restrict (Ioo 0 A ×ˢ (univ : Set Space)) := by
    rw [strip,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,Measure.volume_eq_prod,
      ← Measure.prod_restrict,Measure.restrict_univ]
  rw [e]
  have eq : ((region A φ).indicator j ∘ D) =ᵐ[volume.restrict
      (Ioo 0 A ×ˢ (univ : Set Space))] fun x => j (WithLp.toLp 2 x) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with x hx
    by_cases b : D x ∈ region A φ
    · exact indicator_of_mem b _
    rw [Function.comp_apply,indicator_of_notMem b]
    exact (off _ hx.1 _ b).symm
  refine ⟨k.integrableOn.congr_fun_ae eq,?_⟩
  rw [← integral_indicator m,← mp.integral_comp D.measurableEmbedding,← integral_congr_ae eq]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact indicator_of_notMem (fun b : D x ∈ region A φ => hx ⟨b.1,mem_univ _⟩) _

theorem tensor_limit (w : Pulse.Sample τ v S L C c s P F z g)
    (ha : A ≤ S) (hf : Kinetic.Probe f) (d : ContDiff ℝ 2 ψ) (k : HasCompactSupport ψ)
    (h : ∀ i, Measurable (rate i)) (sg : Singular L rate) :
    Integrable (fun u => cellLap (tensor ψ f) rate (WithLp.toLp 2 u)
      (cellsOf L g (WithLp.toLp 2 u))) (strip A) ∧
    angularLimit A L g (tensor ψ f) rate = ∫ u, cellLap (tensor ψ f) rate
      (WithLp.toLp 2 u) (cellsOf L g (WithLp.toLp 2 u)) ∂strip A := by
  have a := tensor_test hf d.continuous k
  have l := (angular_integrable w ha a (tensor_smooth hf (by simp) d) h sg).2
  apply region_strip a _ l
  intro t ht x hx
  have b (i : Fin 6) : (fun p => cellTest (tensor ψ f) (WithLp.toLp 2 (t,x)) (i,p)) =
      fun _ => 0 := funext fun p => region_off ht hx _
  unfold cellLap
  simp only [b]
  simp [AngleTest.lap,AngleTest.curve,Function.comp_def]

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
