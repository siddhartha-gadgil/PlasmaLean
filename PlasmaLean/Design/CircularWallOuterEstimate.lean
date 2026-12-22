/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFluxMono
public import PlasmaLean.Design.CircularWallPlasmaLaw

/-! # Small mass and small adverse curvature cost at the outer plasma boundary -/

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

open PhaseData

def OuterEstimate (i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) (E ε K : ℝ) :=
  let ρ := i.density (i.normalSpeed Φ)
  i.mass ρ ≤ ε*E ∧ halfCost (i.coefficients ρ) ≤ K*E ∧
    -(ε*E) ≤ i.term (i.normalSpeed Φ)

theorem CurvedFace.outer_estimate (i : CurvedFace) {C ε : ℝ} (pc : 0 < C) (pe : 0 < ε) :
    ∃ (S : Finset FaceMode) (η K : ℝ), 0 < η ∧ 0 < K ∧
    ∀ (Φ : ℝ → Space ≃ₜ Space) (E s r : ℝ), SmoothPath Φ → 0 ≤ E → 0 < s → 0 < r →
    i.Sampling Φ S (η*E) →
    DensityFlux (i.density (i.normalSpeed Φ)) i.toTestFace.map (i.X ∘ i.toTestFace.map) C E 0 s →
    DensityFlux (i.density (i.normalSpeed Φ)) i.toTestFace.map (i.Y ∘ i.toTestFace.map) C E 0 r →
    OuterEstimate i Φ E ε K := by
  obtain ⟨J,pj,bd⟩ := i.allowance
  obtain ⟨S,η,K,pη,pk,get⟩ := i.sample_mass pc (lt_min pe (div_pos pe pj))
  refine ⟨S,η,K,pη,pk,?_⟩
  intro Φ E s r m en ps pr sample fx fy
  obtain ⟨mass,half⟩ := get Φ E s r m en ps pr sample fx fy
  refine ⟨mass.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) en),half,?_⟩
  have c : Continuous (i.density (i.normalSpeed Φ)) :=
    (Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul (i.speed_continuous m)
  have a := mass.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) en)
  rw [div_mul_eq_mul_div,le_div_iff₀ pj] at a
  linarith [bd _ c]

theorem magnetic_majorants (Ψ Χ : ℝ → Space ≃ₜ Space) (F G : Space → Space) (D T : Set Space)
    (L v : ℝ) :
    let E := normalizeCost L (magneticCost Ψ F D + magneticCost Χ G T + v^2)
    0 ≤ normalizeCost L (v^2) ∧ normalizeCost L (v^2) ≤ E ∧
      0 ≤ normalizeCost L (magneticCost Χ G T) ∧ normalizeCost L (magneticCost Χ G T) ≤ E ∧
      0 ≤ normalizeCost L (magneticCost Ψ F D) ∧ normalizeCost L (magneticCost Ψ F D) ≤ E := by
  have a : 0 ≤ magneticCost Ψ F D := by unfold magneticCost; positivity
  have b : 0 ≤ magneticCost Χ G T := by unfold magneticCost; positivity
  dsimp only [normalizeCost]
  refine ⟨by positivity,?_,by positivity,?_,by positivity,?_⟩ <;>
    apply div_le_div_of_nonneg_right _ (sq_nonneg L) <;>
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _) <;> linarith [sq_nonneg v]

end Persist

end PlasmaLean.Circular.Construction.Flow
