/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatThinning

/-! # Finite-time thinning for a nonlinear kinetic pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

/-- Choose one broad width and one narrow threshold before the run,
observation time and center. No lower bound on the observed width enters
the conclusion. In particular this estimate persists up to both endpoints
of the pulse, and the final coefficient does not use the field bound. -/
theorem narrow (pr : 0 < R) (pα : ∀ i, 0 < α i)
    (pM : 0 ≤ M) (pN : 0 ≤ N) (D J : ℝ) :
    ∃ h > (0:ℝ), ∃ u > (0:ℝ),
      ∀ {d : Calibrated} {par : Parameters} {f : ℝ → Space → Cell}
        {G : Fin 6 → Average.Spacetime → Space → ℝ} {Z : Total}
        {U : MaxwellGroup.State} {H : Space → Space} {Y : ℝ → MaxwellGroup.State}
        {P ε L : ℝ},
      let σ := fun j s => α j / s^3
      WholePulse d par masses (charges ε) σ 10 L P M G Z U H Y →
      Every.Traces d par masses (charges ε) σ 10 L P M G Z U H Y f →
      Spatial.Profiles d par f M N D →
      Measurable H → IntegrableOn H (ball 0 (P+1)) →
      (∀ j, Measurable (σ j)) → Singular L σ →
      (∀ i, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), Acceleration ε i (fields U H Y s) J) →
      (∀ i, ∃ ρ : Space → ℝ, Integrable ρ ∧ (∀ p, 0 ≤ ρ p) ∧
        (∫ p, ρ p ∂PhaseMoment.cap D) ≤ 4 ∧
        (∀ᵐ x, ∀ᵐ p, ‖f 0 x (i,p)‖ ≤ ρ p)) →
      ∀ {T z K : ℝ} {g : Space}, T ∈ Icc (0:ℝ) 10 →
      (∫ x in patch (R+1) z h, carriers (f T (x+g))) ≤ h * K →
      ∀ b ∈ Ioc (0:ℝ) u,
        (∫ x in patch R z b, carriers (f T (x+g))) ≤ b * thinCost R K := by
  obtain ⟨a,pa,la⟩ := choose_gate M D R
  choose m pm c using fun i => control pa pr (pα i) pM pN D J
  obtain ⟨l,_,k⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  obtain ⟨u,pu,y⟩ := choose_width (pm l)
    (mul_nonneg (ceiling_nonneg pM D)
      (measureReal_nonneg (μ:=volume) (s:=closedBall (0:Space) (R+1))))
  refine ⟨m l,pm l,u,pu,?_⟩
  intro d par f G Z U H Y P ε L σ w e v mh ih mr sg acc start T z K g ht broad b hb
  refine thin v pa pr pα pM la hb.1 (pm l) ht (y b hb) ?_ broad
  intro i
  obtain ⟨ρ,j,q,d₁,h⟩ := start i
  exact (c i w e v mh ih mr sg (acc i) j q d₁ h hb.1 ht g).mono (k i (Finset.mem_univ i))


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
