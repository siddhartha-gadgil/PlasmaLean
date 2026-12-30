/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleThreshold

/-! # Uniform transfer of the scaled test to finite angular jumps -/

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

variable {m α ρ D r R M N ε : ℝ} {χ : ℝ → ℝ} {ℓ : Space → Space}
    {a : Space → Space → ℝ} {f : Response} {w : Ray} {p : Space} {ξ : ℝ}

open Scale

/-- Transfer the scaled continuum solution back to the discrete angular
model. The integrable launch defect is supported below twice the cutoff. -/
theorem Scaled.discrete {C S B L : ℝ} (s : Scaled m α ℓ a χ f r R M N ε C)
    (ha : 0 ≤ α) (pc : 0 ≤ C) (pe : 0 < ε) (cut : Cut χ ρ D)
    (sa : ContDiff ℝ 2 (Function.uncurry a))
    (small : (α/ρ^3 + (α/ρ^3)^2)*C*ε ≤ 1)
    (bb : ∀ (w : Ray) (p : Space), p ≠ 0 → ‖p‖ ≤ L → ∀ δ > 0,
      |AngleTest.operator (a w) p (α/‖p‖^3) δ| ≤ B/‖p‖^2) :
    ∃ h > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) h, ∀ (w : Ray) (p : Space), p ≠ 0 → ‖p‖ ≤ L →
      ‖V m p‖ ≤ R → let b := scaled m α ℓ χ f
      |(1+⟪V m p,(w:Space)⟫)*b 0 w p - AngleTest.operator (a w) p (α/‖p‖^3) δ| ≤
        2 + (if ‖p‖ ≤ 2*ρ then B/‖p‖^2 else 0) ∧
      ∀ ξ ∈ Icc (0:ℝ) S,
      |(1+⟪V m p,(w:Space)⟫)*deriv (fun s => b s w p) ξ -
        AngleTest.operator (b ξ w) p (α/‖p‖^3) δ| ≤ 2 := by
  obtain ⟨h,i,j⟩ := threshold (scaled m α ℓ χ f) (remap s.smooth) ha cut sa S L
  refine ⟨h,i,?_⟩
  intro δ y w p nz l k
  have b := bb w p nz l δ y.1
  dsimp only
  by_cases c : ‖p‖ ≤ ρ
  · constructor
    · rw [cut.low_value m α ℓ f 0 w c,mul_zero,zero_sub,abs_neg,
        ite_eq_left (show ‖p‖ ≤ 2*ρ by linarith [cut.pos])]
      exact b.trans (le_add_of_nonneg_left (by norm_num))
    intro ξ _
    rw [cut.low_shift m α ℓ f ξ w c,cut.low_operator m α ℓ f ξ w c]
    norm_num
  have e := (not_le.mp c).le
  obtain ⟨u,v⟩ := j δ y w p ⟨e,l⟩
  obtain ⟨d,t⟩ := small_price ha pc pe cut small e
  constructor
  · refine boundary_error (cut.range ‖p‖) ?_ u (tail cut b)
    rw [← mul_assoc]
    exact (s.launch w p nz k).trans d
  intro ξ q
  refine (abs_sub_le _ (ν α p * AngleTest.lap (scaled m α ℓ χ f ξ w) p) _).trans ?_
  have g := (s.residual ξ q.1 w p nz k).trans t
  exact (add_le_add g ((abs_sub_comm _ _).trans_le (v ξ q))).trans_eq (by norm_num)

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
