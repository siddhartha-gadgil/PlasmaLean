/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKineticCentral
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Product tests for local three-dimensional kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T e L b : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × Space → Space} {u₀ : Space → Cell} {g : Fin 6 → Spacetime → Space → ℝ}
    {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}

abbrev TestDomain := ℝ × Space
abbrev DerivSpace := TestDomain →L[ℝ] ℝ

theorem smooth_deriv (c : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ)
    {ε : ℝ} (p : 0 < ε) :
    ∃ g : TestDomain → ℝ, ContDiff ℝ 2 g ∧ ∀ z, ‖fderiv ℝ g z - fderiv ℝ ψ z‖ ≤ ε ∧
      ∀ r : ℝ, (∀ y, ψ y ≠ 0 → ‖y.2‖ < r) → r+1/16 ≤ ‖z.2‖ → g z = 0 := by
  have d := c.continuous_fderiv one_ne_zero
  obtain ⟨δ,j,h⟩ := uniformContinuous_iff.mp
    ((k.fderiv ℝ).uniformContinuous_of_continuous d) ε p
  let a := min δ (1/16)
  have pa : 0 < a := by unfold a; positivity
  let u : ContDiffBump (0 : TestDomain) := ⟨a/2,a,half_pos pa,half_lt_self pa⟩
  let M := ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ)
  have i : LocallyIntegrable (u.normed (Measure.addHaar : Measure TestDomain)) (Measure.addHaar : Measure TestDomain) := u.continuous_normed.locallyIntegrable
  refine ⟨convolution (u.normed (Measure.addHaar : Measure TestDomain)) ψ M (Measure.addHaar : Measure TestDomain),
    u.hasCompactSupport_normed.contDiff_convolution_left M u.contDiff_normed
      c.continuous.locallyIntegrable,fun z => ⟨?_,?_⟩⟩
  · rw [(k.hasFDerivAt_convolution_right M i c z).fderiv,← dist_eq_norm]
    have e : M.precompR TestDomain = ContinuousLinearMap.lsmul ℝ ℝ (E:=DerivSpace) := by
      rfl
    rw [e]
    exact ContDiffBump.dist_normed_convolution_le (φ:=u) d.aestronglyMeasurable
      fun x hx => (h ((mem_ball.mp hx).trans_le (min_le_left _ _))).le
  intro r l hz
  rw [convolution_def]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_cases e : u.normed (Measure.addHaar : Measure TestDomain) y = 0
  · rw [e,map_zero]; rfl
  have b : y ∈ ball (0:TestDomain) a := by
    rw [show a = u.rOut by rfl,← u.support_normed_eq (μ:=Measure.addHaar)]
    exact e
  have by' := (norm_snd_le y).trans ((mem_ball_zero_iff.mp b).le.trans (min_le_right _ _))
  have y0 : ψ (z-y) = 0 := by
    by_contra g
    have t := l _ g
    have m := norm_add_le (z-y).2 y.2
    rw [Prod.snd_sub,sub_add_cancel] at m
    rw [Prod.snd_sub] at t
    linarith
  rw [y0,map_zero]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
