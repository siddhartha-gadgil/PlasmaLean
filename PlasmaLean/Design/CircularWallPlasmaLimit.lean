/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPlasmaStep
public import PlasmaLean.Design.CircularWallPlasmaMagnetic
public import PlasmaLean.Design.CircularWallPlasmaAdiabatic

/-! # The frozen plasma bulk limit without domination hypotheses -/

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

def plasmaCost (Φ : ℝ → Space ≃ₜ Space) (Y : Space → Space) (D : Set Space) (γ p μ : ℝ) :=
  (∫ x in D, ‖deriv (fun t => fieldPath Φ Y t x) 0‖^2) +
    μ*γ*p*(∫ x in D, (deriv (fun t => jacPath Φ t x) 0)^2)

def PlasmaPath (Φ : ℝ → Space ≃ₜ Space) (Y : Space → Space) (D : Set Space)
    (γ p μ : ℝ) (u : ℝ → RegionStep γ) :=
  (∀ᶠ s in 𝓝[≠] (0:ℝ),
      (u s).Mapped D (Φ s '' D) Y ∧ (u s).p = p ∧ (u s).B = pushField (Φ s) Y ∘ Φ s ∧
        (u s).X = Y ∘ Φ s ∧ (u s).J = jacPath Φ s) ∧
  Tendsto (fun s => (u s).bulk μ / s^2) (𝓝[≠] 0) (𝓝 (plasmaCost Φ Y D γ p μ))

theorem SmoothPath.plasma_limit {Φ : ℝ → Space ≃ₜ Space} (h : SmoothPath Φ)
    {K D U : Set Space} (cp : IsCompact K) (sub : D ⊆ K) (md : MeasurableSet D)
    {Y : Space → Space} (vac : VacuumField U Y) (inc : K ⊆ U) (pair : Conserves D K Y)
    {γ : ℝ} (hg : 1 < γ) (p μ : ℝ) : ∃ u, PlasmaPath Φ Y D γ p μ u := by
  have ev := h.plasma cp sub md vac inc pair γ p
  obtain ⟨_,u₀,_⟩ := ev.exists
  let _ : Nonempty (RegionStep γ) := ⟨u₀⟩
  obtain ⟨S,hs,works⟩ := ev.exists_mem
  choose! u hu using works
  refine ⟨u,mem_of_superset hs hu,?_⟩
  have mag := plasma_magnetic cp sub md (jacPath Φ) (fieldPath Φ Y)
    (fun x hx => (h.rates vac x (inc hx)).1) (fun x hx => (h.rates vac x (inc hx)).2)
    (fun x _ => (h.initial Y x).1) (fun x _ => (h.initial Y x).2)
  have ad := plasma_adiabatic cp sub md (jacPath Φ)
    (fun x hx => (h.rates vac x (inc hx)).1) (fun x _ => (h.initial Y x).1) hg p
  have lim := mag.add (ad.const_mul (2*μ))
  unfold plasmaCost
  rw [show ∀ a : ℝ, 2*μ*(γ*p*a/2) = μ*γ*p*a by intro; ring] at lim
  apply lim.congr'
  filter_upwards [hs] with s hS
  obtain ⟨m,ep,eb,ex,ej⟩ := hu s hS
  simp only [RegionStep.bulk,m.measure,ep,eb,ex,ej,fieldPath,Function.comp_apply]
  ring

end Persist

end PlasmaLean.Circular.Construction.Flow
