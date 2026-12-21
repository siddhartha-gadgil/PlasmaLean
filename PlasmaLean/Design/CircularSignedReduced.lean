/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeanSign
public import PlasmaLean.Design.CircularPositiveResponse

/-! # Correcting a twist of either sign without a small-gauge assumption -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r μ : ℝ}

theorem solve_signed_reduced (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    {B P D C : ℝ → ℝ} (hμ : 1/4 ≤ μ)
    (cb : ContDiff ℝ 6 B) (cp : ContDiff ℝ 6 P) (cd : ContDiff ℝ 3 D) (cc : ContDiff ℝ 3 C)
    (pb : Function.Periodic B (2*π)) (pp : Function.Periodic P (2*π))
    (pd : Function.Periodic D (2*π)) (pc : Function.Periodic C (2*π))
    (hp : ∀ t, 0 < P t) (hc : ∀ t, 0 < τ*C t) :
    ∃ (ξ η : ℝ → ℝ) (b : ℝ), Continuous ξ ∧ Continuous η ∧
      Function.Periodic ξ (2*π) ∧ Function.Periodic η (2*π) ∧
      ReducedStep s (shift τ s r) μ B P D C ξ η b := by
  obtain ⟨B₀,fb⟩ := smooth_fourier τ (cb.of_le (by norm_num)) pb
  obtain ⟨P₀,fp⟩ := smooth_fourier τ (cp.of_le (by norm_num)) pp
  obtain ⟨C₀,fc⟩ := smooth_fourier τ cc pc
  apply solve_reduced_of_det hf ht hs hμ fb fp fc
  intro w z hw hz
  have cw := hw.regular hf ht hs hμ cb
  have cz := hz.regular hf ht hs hμ cp
  obtain ⟨D₀,fd⟩ := smooth_fourier τ (cd.add (cc.mul cw)) (pd.add (pc.mul hw.2.1))
  obtain ⟨Z₀,fz⟩ := smooth_fourier τ (cc.mul cz) (pc.mul hz.2.1)
  exact ⟨D₀,Z₀,fd,fz,sign_det fc fz cc.continuous hz.1 hc
    (hz.positive_response hs (by linarith) hp)⟩

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
