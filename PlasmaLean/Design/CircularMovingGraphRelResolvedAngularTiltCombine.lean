/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltAccuracy
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltZones
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleDiscrete

/-! # Joint angular control at the discrete level -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {m α C : Fin 6 → ℝ} {a : Symbol} {ℓ : Fin 6 → Space → Space}
  {A L S X Y P₀ X₀ B M N r R D ρ ε : ℝ}
  {χ H G : ℝ → ℝ} {J : Space → ℝ} {f : Response}

/-- Retain the small cutoff errors and radial estimates simultaneously
for all species, at every sufficiently small positive rotation step. -/
theorem combine (pm : ∀ i, 0 < m i) (e : Smooth a) (ha : ∀ i, 0 ≤ α i)
    (pa : 1 ≤ A) (pB : 0 ≤ B) (pM : 0 ≤ M) (pN : 0 ≤ N) (pe : 0 < ε)
    (pc : ∀ i, 0 ≤ C i) (cp : ∀ i, C i ≤ P₀)
    (v₀ : ∀ i (p : Space), ‖p‖ ≤ A → ‖V (m i) p‖ ≤ r)
    (v : ∀ i (p : Space), ‖p‖ ≤ L → ‖V (m i) p‖ ≤ R)
    (op : ∀ i (w : Ray) (p : Space), p ≠ 0 → ‖p‖ ≤ L →
      ∀ δ > 0, |AngleTest.operator (normal m a i w) p (α i / ‖p‖^3) δ| ≤ B / ‖p‖^2)
    (hρ : 2*ρ ≤ 1) (cut : Cut χ ρ D)
    (sc : ∀ i, Scaled (m i) (α i) (ℓ i) (normal m a i) χ f r R M N ε (C i))
    (small : ∀ i, (α i/ρ^3 + (α i/ρ^3)^2)*C i*ε ≤ 1)
    (ji : Integrable J) (jn : ∀ p, 0 ≤ J p) (jb : (∫ p, J p) ≤ X₀)
    (j : ∀ p : Space, ‖p‖ ≤ A →
      2 + 1 / ‖p‖^2 + (if ‖p‖ ≤ 2*ρ then B / ‖p‖^2 else 0) ≤ J p)
    (lo : Ceiling A S (P₀*M) ρ X α H)
    (hi : Ceiling (max L A) S (P₀*(M+N)) ρ Y α G) :
    ∃ h > (0:ℝ), ∃ b, ∀ δ ∈ Ioc (0:ℝ) h, Control m a (fun i t => α i/t^3)
      A L S (max X₀ X) (max 2 Y) δ b J H G := by
  obtain ⟨h,u,k⟩ := choose_step fun i =>
    (sc i).discrete (S:=S) (ha i) (pc i) pe cut (normal_smooth pm e i) (small i) (op i)
  let b : Kernel := fun ξ i => scaled (m i) (α i) (ℓ i) χ f ξ
  refine ⟨h,u,b,?_⟩
  intro δ hδ
  refine ⟨fun i => (sc i).smooth,ji,jn,jb.trans (le_max_left _ _),lo.cont,
    fun ξ z => (by norm_num : (0:ℝ) ≤ 2).trans (lo.floor ξ z.1),lo.budget.trans (le_max_right _ _),
    hi.cont,fun ξ z => (by norm_num : (0:ℝ) ≤ 2).trans (hi.floor ξ z.1),
    hi.budget.trans (le_max_right _ _),?_,?_⟩
  · intro i w p np l
    apply (k δ hδ i w p np l (v i p l)).1.trans
    by_cases z : ‖p‖ ≤ A
    · rw [ite_eq_left z]
      exact (add_le_add_left (le_add_of_nonneg_right (by positivity : 0 ≤ 1/‖p‖^2)) _).trans (j p z)
    have m : ¬ ‖p‖ ≤ 2*ρ := fun g => z (g.trans (hρ.trans pa))
    rw [ite_eq_right z,ite_eq_right m,add_zero]
    exact le_max_left _ _
  intro ξ x i w p np l
  have g (z : ‖p‖ ≤ A) : 2 + 1/‖p‖^2 ≤ J p := by
    apply le_trans _ (j p z)
    apply le_add_of_nonneg_right
    split <;> positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (sc i).two_regions cut (ha i) pa (pc i) (cp i) pM pN
    lo hi x.1 w p np l (v i p l) (v₀ i p) g
  exact ⟨h₁,h₂,h₃,((k δ hδ i w p np l (v i p l)).2 ξ x).trans h₄⟩

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
