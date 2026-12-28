/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalField

/-! # Fixing the Maxwell representative at the initial time -/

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


namespace CompleteRun

variable {D : Set Space} {duration : (0:ℝ) ≤ 10}
    (r : CompleteRun v H x y (chargeUnit ε) 10 duration P P₀ R N Q L s rate Λ tol)
    (b : LaunchCap.Bounds v H C₀) (mh : Measurable H)
    (d : Observed D (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J C₁)

/-- The initial data are defined on every magnetic line. Later slices
are unchanged, and the field ceiling still precedes the dilation. -/
def canonical : Observed D (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J
    (max C₁ (‖readB‖ * C₀ + C₀)) where
  E := fun t z => if t = 0 then 0 else d.E t z
  B := fun t z => if t = 0 then v.field H (Dilation.back Λ z) else d.B t z
  measE := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const d.measE
  measB := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((LaunchCap.field_measurable v mh).comp (show Measurable (fun w : ℝ × Space =>
        Dilation.back Λ w.2) by unfold Dilation.back; fun_prop)) d.measB
  nonneg := d.nonneg.trans (le_max_left _ _)
  bound := by
    intro t z
    by_cases n : t = 0
    · simp only [n,ite_true,norm_zero]
      exact ⟨d.nonneg.trans (le_max_left _ _),(b.field _).trans (le_max_right _ _)⟩
    rw [ite_eq_right n,ite_eq_right n]
    exact ⟨(d.bound t z).1.trans (le_max_left _ _),(d.bound t z).2.trans (le_max_left _ _)⟩
  eq := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,d.eq] with t ht e
    simpa only [ite_eq_right ht.1.ne'] using e

theorem canonical_every (h : d.Every) : (r.canonical b mh d).Every := by
  intro t ht
  by_cases n : t = 0
  · subst t
    filter_upwards [(r.run 0).nominal.2.2.1] with z e _
    simp only [canonical,ite_true,MaxwellGroup.initial,e,Function.comp_apply,
      RelBackground.read_magnetic,RelBackground.read_electric,Pi.sub_apply,sub_add_cancel,and_self]
  simpa only [canonical,ite_eq_right n] using h t ht

theorem canonical_eq {t : ℝ} (n : t ≠ 0) :
    (r.canonical b mh d).E t = d.E t ∧ (r.canonical b mh d).B t = d.B t := by
  simp [canonical,n]

end CompleteRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
