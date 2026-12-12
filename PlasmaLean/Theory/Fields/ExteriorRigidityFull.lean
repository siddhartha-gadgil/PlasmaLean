/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PoleJetCore
public import PlasmaLean.Theory.Fields.ExteriorRigidity

/-!
# The exterior rigidity theorem (note §10–16), unconditional

Discharges the hypothesis `PoleTest` of `VacuumField.exterior_rigidity_of_poleTest` with the
certified pole test `pole_eq_zero`.

On-demand module (its import `PoleJetCore` is a heavy certificate kept out of the default
build); checked by `scripts/check_axioms_heavy.lean`. Completes Q-40 (N-219).
-/

@[expose] public section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank
open scoped RealInnerProductSpace

/-- **The pole test holds**, by the certificate `pole_eq_zero`. -/
theorem poleTest : PoleTest := fun _ _ _ hL hj hk h0 h1 => pole_eq_zero hL hj hk h0 h1

/-- **The exterior rigidity theorem (note §10–16).** A vacuum field on a connected region
containing the exterior of a ball, decaying as `O(‖x‖⁻³)`, not eventually zero, and weakly
quasisymmetric on a nonempty open subset, is rotationally symmetric about a line: `[K, B] = 0`
and `K · B = 0` on the whole region for `K y = a × (y − c)` with `a ≠ 0`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_rigidity {D T : Set Space}
    {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) :
    ∃ c a : Space, a ≠ 0 ∧ ∀ x ∈ D,
      VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧ ⟪cross a (x - c), B x⟫ = 0 :=
  hB.exterior_rigidity_of_poleTest poleTest hD hR hext hdec hne hTD hT hx₀ h hψ

end PlasmaLean.Fields.PoleJet
