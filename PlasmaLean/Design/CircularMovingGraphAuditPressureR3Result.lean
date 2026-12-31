/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3ParameterLimit

/-! # The Hamilton–Jacobi pressure iteration on a half-width strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

/-- Solution of the pressure equation for periodic Hamiltonians.
The constants are chosen before the frequency, the Hamiltonian, the lift,
and any parameter domain. The first assertion applies pointwise, allowing
different error bounds at different parameter values. The second uses
the same deterministic answer for all values of the parameter.

The input lower bound is for the real part of the mean twist. Neither a
normalised initial Jacobian nor an exact base member is required. -/
theorem hjsolve {η ρ K σ₀ : ℝ} (d : η ∈ Ioc (0:ℝ) (1/2)) (p : 0 < ρ)
    (k : 1 ≤ K) (u : σ₀ ∈ Ioc (0:ℝ) 1) :
    ∃ eStar > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ {ω : ℝ}, |ω| ≤ K → ω ∈ retained η 3 →
      (∀ {H : Hamiltonian} {g : Labels} {e₀ : ℝ},
        Controlled H g σ₀ ρ K → Errors H ω g σ₀ e₀ → e₀ ≤ eStar →
        Solved H ω g (solution H ω g) σ₀ ρ K e₀ C) ∧
      (∀ {U : Set ℂ} {H : ℂ → Hamiltonian} {g : Lift},
        IsOpen U → (∀ t ∈ U, Controlled (H t) (g t) σ₀ ρ K) →
        (∀ t ∈ U, Errors (H t) ω (g t) σ₀ eStar) →
        Varies H g U σ₀ ρ → Separate g U σ₀ →
        Joint (fun t => solution (H t) ω (g t)) U (σ₀/2)) := by
  refine ⟨_,threshold_pos η p k u.1,coefficient η ρ K σ₀,le_max_left _ _,?_⟩
  intro ω w j
  exact ⟨fun c b h => hjsolve_single d p k u w j c b h,
    fun o c b v l => hjsolve_parameter d p k u w j o c b v l⟩

/-- Existential form, including reality and exact zero error. -/
theorem hjsolve_exists {η ρ K σ₀ : ℝ} (d : η ∈ Ioc (0:ℝ) (1/2)) (p : 0 < ρ)
    (k : 1 ≤ K) (u : σ₀ ∈ Ioc (0:ℝ) 1) :
    ∃ eStar > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ {ω : ℝ} {H : Hamiltonian} {g : Labels} {e₀ : ℝ},
      |ω| ≤ K → ω ∈ retained η 3 → Controlled H g σ₀ ρ K →
      Errors H ω g σ₀ e₀ → e₀ ≤ eStar →
      ∃ h : Labels, h.Smooth (σ₀/2) ∧ Solves H ω h (σ₀/2) ∧ Size (σ₀/2) h g (C*e₀) ∧
        (RealOn H g σ₀ ρ → g.real → h.real) ∧ (e₀ = 0 → h = g) := by
  obtain ⟨e,pe,C,l,f⟩ := hjsolve d p k u
  refine ⟨e,pe,C,l,?_⟩
  intro ω H g e₀ w j c b t
  have a := (f w j).1 c b t
  exact ⟨_,a.controlled.smooth,a.exact,a.distance,a.real,a.fixed⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
