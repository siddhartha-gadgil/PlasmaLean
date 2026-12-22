/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPlasmaRates

/-! # Frozen plasma energy steps on a smooth path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem SmoothPath.plasma {Φ : ℝ → Space ≃ₜ Space} (h : SmoothPath Φ)
    {K D U : Set Space} (cp : IsCompact K) (sub : D ⊆ K) (md : MeasurableSet D)
    {Y : Space → Space} (vac : VacuumField U Y) (inc : K ⊆ U) (pair : Conserves D K Y)
    (γ p : ℝ) : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∃ u : RegionStep γ,
      u.Mapped D (Φ s '' D) Y ∧ u.p = p ∧ u.B = pushField (Φ s) Y ∘ Φ s ∧
        u.X = Y ∘ Φ s ∧ u.J = jacPath Φ s := by
  obtain ⟨δ,pδ,cons⟩ := pair
  have near := uniform_on_shell cp (isOpen_lt (h.forward.continuous.dist continuous_snd)
    (continuous_const (y := δ))) (fun x _ => by simpa [h.start] using pδ)
  have inside := uniform_on_shell cp (vac.isOpen.preimage h.forward.continuous)
    (fun x hx => by simpa [h.start] using inc hx)
  filter_upwards [near,inside] with s hs hi
  have im : Φ s '' K ⊆ U := by rintro _ ⟨x,hx,rfl⟩; exact hi x hx
  have cy := vac.contDiffOn.continuousOn
  have cb := push_cont (h.reg s) (fun x _ => h.nz s x) (cy.mono inc)
  apply make_plasma_region cp sub md (Φ s) _ Y (fun _ _ => (h.reg s).contDiffAt)
    (fun x _ => h.nz s x) cb (cy.mono inc) (cy.mono im) _ γ p
  let d := fun x => Φ s x - x
  have eq : slide d 1 = Φ s := by ext x; simp [slide,d]
  have fr : Frozen D d Y (pushField (Φ s) Y ∘ Φ s) (jacPath Φ s) := by
    filter_upwards [ae_restrict_mem md] with x hx
    have de := (((h.reg s).differentiable one_ne_zero x).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
    change fderiv ℝ d x = _ at de
    rw [de]
    simp only [sub_apply,ContinuousLinearMap.id_apply,add_sub_cancel]
    exact push_law Y (fun y _ => h.nz s y) x hx
  have e := cons d _ _ (fun _ _ => ((h.reg s).sub contDiff_id).contDiffAt)
    (fun x hx => by rw [show ‖d x‖ = dist (Φ s x) x from (dist_eq_norm _ _).symm]
                    exact (hs x hx).le) fr
  rw [eq] at e
  exact e

end Persist

end PlasmaLean.Circular.Construction.Flow
