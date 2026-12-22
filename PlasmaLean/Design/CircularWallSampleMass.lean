/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDirectionShellEndpoints

/-! # Spectral control by thin shell samples -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem CurvedFace.sample_mass (i : CurvedFace) {C ε : ℝ} (pc : 0 < C) (pe : 0 < ε) :
    ∃ (S : Finset FaceMode) (η K : ℝ), 0 < η ∧ 0 < K ∧
    ∀ (Φ : ℝ → Space ≃ₜ Space) (E s r : ℝ), SmoothPath Φ → 0 ≤ E → 0 < s → 0 < r →
    i.Sampling Φ S (η*E) →
    DensityFlux (i.density (i.normalSpeed Φ)) i.toTestFace.map (i.X ∘ i.toTestFace.map) C E 0 s →
    DensityFlux (i.density (i.normalSpeed Φ)) i.toTestFace.map (i.Y ∘ i.toTestFace.map) C E 0 r →
    i.mass (i.density (i.normalSpeed Φ)) ≤ ε*E ∧
    halfCost (i.coefficients (i.density (i.normalSpeed Φ))) ≤ K*E := by
  obtain ⟨B,pb,spec⟩ := i.toClockFace.spectral pc
  obtain ⟨S,η,pη,thin⟩ := thin_modes i.irr pb pe
  refine ⟨S,η,ε+2*B*(1+ε),pη,by positivity,?_⟩
  intro Φ E s r m en ps pr sample fx fy
  obtain ⟨T,act,em,sum,dual,low⟩ := sample
  let ρ := i.density (i.normalSpeed Φ)
  have c : Continuous ρ := (Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
    (i.speed_continuous m)
  have cp : Continuous (i.weighted ρ) := c.mul i.speed_form.continuous
  have pd : 0 ≤ i.mass ρ := faceCost_nonneg cp
  have tests : i.Tests T C E (i.mass ρ) 0 r :=
    ⟨sum,dual,Or.inr ⟨s,ps,density_flux i.ak i.emb.immersion i.ax act fx⟩,
      density_flux i.ak i.emb.immersion i.ay act fy⟩
  have modes := spec T E (i.mass ρ) 0 r (η*E) S en pd le_rfl pr tests low
  rw [zero_div,add_zero] at modes
  obtain ⟨a,b,c',d,e⟩ := modes
  obtain ⟨mass,_,half⟩ := thin (i.modes T) E (i.mass ρ) en a b c' d e
  rw [em] at half
  exact ⟨mass,half⟩

end PlasmaLean.Circular.Construction.Flow.Persist
