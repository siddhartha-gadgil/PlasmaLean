/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditReferenceWall
public import PlasmaLean.Design.CircularMovingGraphAuditOuterScaleFamily

/-! # The pressure and moving families for the reference in the fixed-wall theorem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy
open Newton.OuterAudit

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {c : ℝ} {f : ℝ → ℝ} {r : ℝ}

open WindingAudit

/-- The reference supplied by both `reference` and `coil_wall_reference`
admits the analytic pressure family and moving estimates for every
admissible inner Diophantine cutoff, at the same scale. -/
theorem Basis.moving {η η₀ : ℝ} (h : Basis p R z ι η₀)
    (pg : 0 < 2*η) (lg : 2*η < η₀) :
    ∃ (g : Surface (induced (torusMap R z) (target p ∘ torusMap R z)) ι)
      (ρ s₀ C₀ r m₀ M₀ L D δ N : ℝ) (J : ℝ → Lift) (A : ℝ → ℂ → Newton.Angular),
      WindingAudit.Family g η ρ s₀ C₀ r m₀ M₀ L D J A ∧
      patch ι (2*η) ρ = retained η 3 ∩ Icc (ι-ρ) (ι+ρ) ∧
      m₀ ≤ M₀ ∧ (∃ seed : ImmersedSeed (torusMap R z) (target p ∘ torusMap R z) ι,
        physical J A ι 0 = seed.F) ∧ (J ι 0).b = 0 ∧
      0 < δ ∧ 0 < N ∧ WindingCollar R z (target p) ι η ρ r δ N J A ∧
      ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ γ ∈ Ioc (0:ℝ) η,
        ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ μ P Q K : ℝ, 0 < μ → Q < P → 0 < Q → 0 < K →
        ∀ᶠ ℓ : ℝ in atTop, ∀ u t x y : ℝ,
        0 < u → 0 < t → ℓ^2*u^3 = μ*(P-Q) → ℓ^2*t = μ*P →
        x ∈ retained η 3 → |x-ι| < 2*u^2 → |y-ι| ≤ K*t →
        let V := thickening δ (range (torusMap R z))
        let β := (J x (u^3:ℝ)).b.re
        x ∈ patch ι (2*η) ρ ∧ |u^3| < ρ/2 ∧ t-u^3 = μ*Q / ℓ^2 ∧
        ∃ (Y : WindingTrace (torusMap R z) (target p ∘ torusMap R z) (u^3) x r β)
          (B : Space → Space), fderiv ℝ Y.F = fderiv ℝ (physical J A x (u^3)) ∧
          VacuumField V B ∧ (∀ q, B (torusMap R z q) = Y.X q) ∧
          (∀ q ∈ V, ‖B q-target p q‖ ≤ N*(|x-ι|+|u^3|) ∧
            ‖fderiv ℝ B q-fderiv ℝ (target p) q‖ ≤ N*(|x-ι|+|u^3|)) ∧
          Moving R z V B (t-u^3) x y β γ s C m M := by
  obtain ⟨F,d,a,l,inside,core⟩ := h.sectionData
  exact moving_scales d h.torus inside h.vacuum h.analytic core
    (η₀ := η₀) (fun j hj k => by simpa only [pow_one] using h.diophantine j hj k) pg lg

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
