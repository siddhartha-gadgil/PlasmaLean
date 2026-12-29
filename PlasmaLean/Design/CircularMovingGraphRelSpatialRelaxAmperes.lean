/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxDetector

/-! # Damping of the physical meridional conduction reading in amperes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)


open Conduction Fields.QSRank
theorem amperes_eq (he : 0 < ε) (A : Space → Space) (t : ℝ) :
    currentSI r A t = currentFactor ε *
      (Λ⁻¹ * Conduction.current r (A ∘ Dilation.back Λ) t) := by
  rw [current_restore r he A t]
  simp only [Conduction.current,Conduction.scale,real_inner_smul_right,integral_const_mul,
    Function.comp_apply]

theorem amperes_small (he : 0 < ε) (pl : 0 < Λ) (A : Space → Space) {t δ : ℝ}
    (pd : 0 < δ)
    (h : |Conduction.current r (A ∘ Dilation.back Λ) t| ≤
      δ / (|currentFactor ε|+1) * Λ^2) :
    |currentSI r A t| < δ * Λ := by
  rw [amperes_eq r he,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr pl)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_pos.mpr pl).le)
    (abs_nonneg _)).trans_lt ?_
  have : 0 < |currentFactor ε| + 1 := by positivity
  field_simp
  linarith

variable (d x y P P₀ R N Q)

/-- Simultaneous in time, solution and profile. Only one *signed*
net measurement per profile is bounded. -/
theorem amperes (cal : CollarEnergy.Reference d x y ε P P₀ R N Q)
    (he : 0 < ε) (pm : 0 ≤ P.A+10*N) :
    ∃ h : ℝ, 0 < h ∧ ∀ B : ℝ, 0 ≤ B → ∀ δ : ℝ, 0 < δ →
    ∃ F : Fin 6 → ℝ, (∀ i, 0 < F i) ∧ ∀ᶠ Λ : ℝ in atTop,
    ∀ {L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}, (∀ i, F i ≤ α i) →
    ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ),
    ∀ f, Band h B Λ f → ∀ t ∈ Icc (0:ℝ) 10, |currentSI r (cut f) t| < δ * Λ := by
  obtain ⟨h,p,k⟩ := half_detector d
  refine ⟨h,p,?_⟩
  intro B pb δ pd
  obtain ⟨D,u,w⟩ := k B pb
  obtain ⟨F,pf,a⟩ := signed d x y P P₀ R N Q cal pm (coordVec 1) u
    (show 0 < δ/(|currentFactor ε|+1) by positivity)
  refine ⟨F,pf,?_⟩
  filter_upwards [a,w,eventually_gt_atTop (0:ℝ)] with Λ j v pl L C s α g r f q t ht
  obtain ⟨b,b₁,b₂⟩ := v f q
  exact amperes_small r he pl (cut f) pd (j g r b₁ _ b₂ t ht)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
