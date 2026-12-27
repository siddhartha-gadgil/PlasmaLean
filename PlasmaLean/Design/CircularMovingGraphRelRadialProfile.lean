/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialStress

/-! # Current and physical pressure of the calibrated smooth momentum profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- Current and full stress of an actual population in physical momentum
coordinates, with abundance included in ρ. -/
structure MomentumLaw (ρ : Measure Space) (m U : ℝ) : Prop where
  finite : IsFiniteMeasure ρ
  spherical : Spherical ρ
  moment : pressureMoment ρ m = U
  integrable : Integrable (Profile.speedVector m) ρ
  current : (∫ p, Profile.speedVector m p ∂ρ) = 0
  stress_int : ∀ a b : Space, Integrable (fun p => ⟪a,p⟫ * ⟪b,Profile.speedVector m p⟫) ρ
  tensor : ∀ a b : Space, stress ρ m a b = 2/3*U*⟪a,b⟫

/-- The scalar pressure moment determines the tensor and current without
any shape hypothesis beyond spherical symmetry and bounded kinetic support. -/
theorem momentum_law {ρ : Measure Space} [IsFiniteMeasure ρ] {m cap U : ℝ}
    (s : Spherical ρ) (hm : 0 < m) (cut : ∀ᵐ p ∂ρ, shellK m p ≤ cap)
    (e : pressureMoment ρ m = U) : MomentumLaw ρ m U := by
  obtain ⟨i,j⟩ := spherical_current s hm
  exact ⟨inferInstance,s,e,i,j,stress_int hm cut,fun a b => by rw [stress_scalar s hm cut,e]⟩

/-- A smooth radial profile, in particular any calibrated blend, specifies an
orthogonally invariant probability measure with its prescribed pressure. -/
theorem profile_law {m cap : ℝ} (p : Profile m cap) (hm : 0 < m) :
    MomentumLaw p.law m p.pressure := by
  refine momentum_law ?_ hm (p.support.mono fun _ h => h.2)
    (p.mean_eq (pressureAt m)).symm
  intro e
  refine invariant_density e e.measurePreserving
    p.window.smooth.continuous.measurable.ennreal_ofReal fun x => ?_
  exact congrArg ENNReal.ofReal (p.window.radial _ _ (e.norm_map x))

/-- Equivalent density formula in physical momentum variables. -/
theorem profile_stress {m cap : ℝ} (p : Profile m cap) (hm : 0 < m) (a b : Space) :
    (∫ x, p.density x * (⟪a,x⟫ * ⟪b,Profile.speedVector m x⟫)) =
      2/3*p.pressure*⟪a,b⟫ := by
  refine Eq.trans ?_ ((profile_law p hm).tensor a b)
  rw [stress,Profile.law,integral_withDensity_eq_integral_toReal_smul
    p.window.smooth.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (p.window.nonneg x),smul_eq_mul]

/-- Pressure tensors and vanishing currents for the actual slow helium and
electron laws, simultaneously for every admissible control value. -/
theorem calibrated_laws (p : Calibrated) {u : ℝ} (hu : u ∈ Icc 13 31) :
    MomentumLaw p.ash.law (restEnergy Bosch.A) p.ash.pressure ∧
    MomentumLaw (p.blend hu).law (restEnergy Bosch.electron) u := by
  refine ⟨profile_law p.ash (by linarith only [mass_bounds.2.2.2.2]),?_⟩
  have h := profile_law (p.blend hu) (by linarith only [mass_bounds.1])
  rw [(p.blend_values hu).1] at h
  exact h

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
