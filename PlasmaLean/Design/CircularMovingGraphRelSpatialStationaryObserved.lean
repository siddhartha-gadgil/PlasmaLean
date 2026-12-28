/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseField

/-! # Stationary electromagnetic representatives on undisturbed regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse Pulse.Spatial Cuts

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P₀ R N Q L ε Λ : ℝ} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {s : Sensors} {u : ℝ → Space → Cell}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


namespace MeteredRun

variable {D : Set Space} {C F : ℝ}

/-- Fix the representative at all times outside the largest causal collar.
This is a pointwise choice on an open set on which the weak solution already
agrees almost everywhere with the initial field on every time slice. -/
theorem stationary_observation (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (w : WallData v H μ p₁ p₂ β i o U V A W Ψ F) (pl : 0 < Λ)
    (b : LaunchCap.Bounds v H C₀) (mh : Measurable H)
    (d : Observed D (r.run.run 0).u₀ (H ∘ Dilation.back Λ) r.run.J C₁) (hd : d.Every) :
    ∃ e : Observed D (r.run.run 0).u₀ (H ∘ Dilation.back Λ) r.run.J
        (max C₁ (‖readB‖ * C₀ + C₀)), e.Every ∧
      ∀ t z, t = 0 ∨ z ∉ collar v Λ 23 →
        e.E t z = 0 ∧ e.B t z = v.field H (Dilation.back Λ z) := by
  classical
  let S := {p : ℝ × Space | p.1 = 0 ∨ p.2 ∉ collar v Λ 23}
  have ms : MeasurableSet S := (measurableSet_eq_fun measurable_fst measurable_const).union
    ((collar_compact v pl 23).isClosed.measurableSet.compl.preimage measurable_snd)
  let E := fun t z => if (t,z) ∈ S then (0:Space) else d.E t z
  let B := fun t z => if (t,z) ∈ S then v.field H (Dilation.back Λ z) else d.B t z
  have eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
      ∀ᵐ z ∂volume, z ∈ meterSet D →
        let Y := forced (r.run.run 0).u₀ (fun s => -r.run.J s) t z
        E t z = readE Y ∧ B t z = readB Y + (H ∘ Dilation.back Λ) z := by
    filter_upwards [hd t ht,r.frozen_off_collar w pl ht,(r.run.run 0).nominal.2.2.1] with z h f u hz
    by_cases j : (t,z) ∈ S
    · have k : forced (r.run.run 0).u₀ (fun s => -r.run.J s) t z = (r.run.run 0).u₀ z := by
        rcases (show t = 0 ∨ z ∉ collar v Λ 23 from j) with rfl|out
        · rw [MaxwellGroup.initial]
        exact f fun a => out (cthickening_mono (show t+13 ≤ 23 by linarith [ht.2]) _ a)
      simp only [E,B,ite_eq_left j,k,u,Function.comp_apply,RelBackground.read_magnetic,
        RelBackground.read_electric,Pi.sub_apply,sub_add_cancel,and_self]
    simpa only [E,B,ite_eq_right j] using h hz
  refine ⟨⟨E,B,Measurable.ite ms measurable_const d.measE,
    Measurable.ite ms ((LaunchCap.field_measurable v mh).comp
      (show Measurable (fun p : ℝ × Space => Dilation.back Λ p.2) by unfold Dilation.back; fun_prop))
      d.measB,d.nonneg.trans (le_max_left _ _),?_,?_⟩,eq,?_⟩
  · intro t z
    by_cases j : (t,z) ∈ S
    · simp only [E,B,ite_eq_left j,norm_zero]
      exact ⟨d.nonneg.trans (le_max_left _ _),(b.field _).trans (le_max_right _ _)⟩
    simp only [E,B,ite_eq_right j]
    exact ⟨(d.bound t z).1.trans (le_max_left _ _),(d.bound t z).2.trans (le_max_left _ _)⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact eq t (Ioc_subset_Icc_self ht)
  intro t z h
  simp only [E,B,ite_eq_left (show (t,z) ∈ S from h),and_self]

end MeteredRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
