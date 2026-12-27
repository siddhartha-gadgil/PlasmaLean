/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundState
public import PlasmaLean.Design.CircularMovingGraphBulkDilation
public import PlasmaLean.Design.CircularMovingWeakCross
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import PlasmaLean.Design.CircularMovingGraphPulseFamily

/-! # Incident fields for the relativistic phase transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
open Fields MeasureTheory Set Filter Topology MaxwellGroup CoilControl
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open scoped ENNReal NNReal ContDiff
open GraphMetric Stress PhaseData Forms Fields.QSRank Vacuum SmoothBoundary Metric
open scoped RealInnerProductSpace

variable {L : ℝ}

theorem scaled_mem (pl : 0 < L) {Y : Space → Space} (a : MemLp Y 2 volume) :
    MemLp (Y ∘ Dilation.back L) 2 volume := by
  have m : AEStronglyMeasurable (Y ∘ Dilation.back L) volume :=
    a.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero pl.ne'))
  exact (memLp_two_iff_integrable_sq_norm m).mpr
    (((memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mp a).comp_smul
      (inv_ne_zero pl.ne'))

theorem scaled_weak (pl : 0 < L) {Y : Space → Space} (a : WeakSolenoidal univ Y) :
    WeakSolenoidal univ (Y ∘ Dilation.back L) := by
  have d : (fun x : Space => L • x) '' univ = univ := by
    exact eq_univ_of_forall fun x => ⟨L⁻¹ • x,mem_univ _,smul_inv_smul₀ pl.ne' _⟩
  have h := dilate_weak pl a
  rw [d] at h
  exact h

theorem scaled_curl (L : ℝ) (Y : Space → Space) (x : Space) :
    fieldCurl (Y ∘ Dilation.back L) x = L⁻¹ • fieldCurl Y (Dilation.back L x) := by
  change curlOp (fderiv ℝ (fun y => Y (L⁻¹ • y)) x) = L⁻¹ • curlOp (fderiv ℝ Y (L⁻¹ • x))
  rw [fderiv_comp_smul]
  ext i
  fin_cases i <;> simp [curlOp,mul_sub]

variable {l : ℝ} {K : Set Space} {n : ℕ} {j : Jet K n}
    {A B D E : AnglePoint → Space} (v : TraceVacuum l j A B D E)
    {H : Space → Space} {W : Set Space}

theorem scaled_stationary (vac : VacuumField W H) (sub : K ⊆ W) {u : State}
    (e : ∀ᵐ x, u x = magnetic (((v.field H-H) ∘ Dilation.back L) x))
    {a : Space} {R : ℝ} (inc : closedBall a R ⊆ Dilation.back L ⁻¹' away v) :
    WaveZone.Stationary u a R := by
  have c : ContDiff ℝ 1 (Dilation.back L) := by unfold Dilation.back; fun_prop
  have op : IsOpen (away v) := (v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed.union
    v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed).isOpen_compl
  refine patch (op.preimage c.continuous) inc ?_ ?_ (e.mono fun _ j _ => j)
  · intro x hx
    exact ((smooth_away v vac sub hx).1.comp x c.contDiffAt).contDiffWithinAt
  intro x hx
  rw [scaled_curl,(smooth_away v vac sub (inc (ball_subset_closedBall hx))).2,smul_zero]

theorem scaled_initial (vac : VacuumField W H) (sub : K ⊆ W) (ej : j = jet K n H)
    (i : CurvedFace) (oi : i.Outward (core i.R i.z)) (Ψ : Space ≃ₜ Space)
    (face : ∀ r, Ψ (i.toTestFace.map r) = torusMap v.R v.z r)
    (dom : Ψ '' core i.R i.z = core v.R v.z) (pl : 0 < L) :
    ∃ u : State, RealState u ∧
      (∀ᵐ x, u x = magnetic (((v.field H-H) ∘ Dilation.back L) x)) ∧
      (∀ (a : Space) (R : ℝ), closedBall a R ⊆ Dilation.back L ⁻¹' away v →
        WaveZone.Stationary u a R) ∧
      ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence u φ ψ = 0 := by
  have m := scaled_mem pl (step_mem v vac sub)
  have h := scaled_weak pl (coil_initial v vac sub ej i oi Ψ face dom).1
  exact ⟨coilState m,coil_real m,coil_ae m,fun _ _ => scaled_stationary v vac sub (coil_ae m),
    magnetic_divergence h (coil_ae m)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
