/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLocalWork
public import PlasmaLean.Design.CircularMovingGraphVacuumInterior
public import PlasmaLean.Design.CircularMovingGraphInteriorCurrent

/-! # Bulk ideal stability of the realized piecewise field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.LocalEnergy

open scoped RealInnerProductSpace

/-- Fixed-region ideal work inequality and magnetic energy identity for a
physical pressure profile. Only perturbations supported inside the region enter. -/
def BulkStable (U : Set Space) (B : Space → Space) (P : Space → ℝ) (μ γ : ℝ) : Prop :=
  (∀ V : Space → Space, ContDiff ℝ 2 V → HasCompactSupport V → tsupport V ⊆ U →
    0 ≤ -(∫ x, ⟪V x,force μ γ (P x) B V x⟫)) ∧
  (∀ A : Space → Space, ContDiff ℝ 1 A → HasCompactSupport A → tsupport A ⊆ U →
    (∫ x, ‖B x + fieldCurl A x‖ ^ 2 - ‖B x‖ ^ 2) = ∫ x, ‖fieldCurl A x‖ ^ 2)

theorem bulk_stable {U : Set Space} {B : Space → Space} {P : Space → ℝ} {μ γ p : ℝ}
    (pm : 0 < μ) (pg : 0 ≤ γ) (pp : 0 ≤ p) (vac : VacuumField U B)
    (hp : ∀ x ∈ U, P x = p) : BulkStable U B P μ γ := by
  refine ⟨?_,fun _ ca k sub => magnetic_excess ca k sub vac⟩
  intro V cv kv sub
  have eq (x) : ⟪V x,force μ γ (P x) B V x⟫ = ⟪V x,force μ γ p B V x⟫ := by
    by_cases hx : x ∈ U
    · rw [hp x hx]
    simp [image_eq_zero_of_notMem_tsupport (mt (@sub x) hx)]
  simp_rw [eq]
  exact stable pm pg pp vac cv kv sub

end Persist.LocalEnergy

namespace Persist.TraceVacuum
open LocalEnergy CoilControl
open scoped Classical

variable {l : ℝ} {K : Set Space} {n : ℕ} {j : CoilControl.Jet K n}
    {a b d e : AnglePoint → Space} (v : TraceVacuum l j a b d e) (H : Space → Space)

/-- Interior vacuum regularity of the actual field in the shell. -/
theorem vacuum_shell : VacuumField (core v.S v.w \ closure (core v.R v.z)) (v.field H) := by
  let U := core v.S v.w \ closure (core v.R v.z)
  have op : IsOpen U := v.dom.oo.sdiff isClosed_closure
  have vac := GraphMetric.vacuum_interior v.shellVac op (fun _ hx =>
    v.dom.middle ⟨subset_closure hx.1,fun h => hx.2 (subset_closure h)⟩)
  have h : EqOn (v.field H) v.G U := by
    intro x hx
    rw [field,piecewise_eq_of_notMem _ _ _ (show x ∉ core v.R v.z from
      fun h => hx.2 (subset_closure h)),piecewise_eq_of_mem _ _ _ hx.1]
  have eq (x) (hx : x ∈ U) : v.field H =ᶠ[𝓝 x] v.G :=
    Filter.mem_of_superset (op.mem_nhds hx) h
  refine ⟨op,vac.contDiffOn.congr h,?_,?_⟩
  · intro x hx
    rw [fieldDiv,(eq x hx).fderiv_eq,← fieldDiv,vac.div_eq_zero x hx]
  · intro x hx
    rw [fieldCurl,(eq x hx).fderiv_eq,← fieldCurl,vac.curl_eq_zero x hx]

/-- Both open plasma regions admit the ideal work inequality, independently of
the current on their boundaries. No claim here concerns interface motion. -/
theorem bulk_stability {μ γ p q : ℝ} (pm : 0 < μ) (pg : 0 ≤ γ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    BulkStable (core v.R v.z) (v.field H) (v.pressure p q) μ γ ∧
    BulkStable (core v.S v.w \ closure (core v.R v.z)) (v.field H) (v.pressure p q) μ γ := by
  have c := GraphMetric.vacuum_interior v.coreVac v.dom.oi (subset_closure.trans v.dom.first)
  refine ⟨bulk_stable pm pg pp (v.vacuum_field_core H c) ?_,
    bulk_stable pm pg pq (v.vacuum_shell H) ?_⟩
  · exact fun _ hx => piecewise_eq_of_mem _ _ _ hx
  · intro x hx
    rw [pressure,piecewise_eq_of_notMem _ _ _ (show x ∉ core v.R v.z from
      fun h => hx.2 (subset_closure h)),piecewise_eq_of_mem _ _ _ hx.1]

end Persist.TraceVacuum
end PlasmaLean.Circular.Construction.Flow
