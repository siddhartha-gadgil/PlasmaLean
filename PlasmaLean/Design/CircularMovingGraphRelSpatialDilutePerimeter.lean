/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteMeasure
public import PlasmaLean.Design.CircularMovingGraphCutGauss
public import PlasmaLean.Design.CircularMovingGraphBulkDilation

/-! # Exact scaling of distributional perimeter -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

open scoped Pointwise
open Vacuum
namespace Dilute

variable {k : ℝ} {D : Set Space}

theorem divergence (p : 0 < k) (m : MeasurableSet D) (Y : Space → Space) :
    (∫ x in region k D, fieldDiv (Y ∘ back k) x) = k^2 * ∫ x in D, fieldDiv Y x := by
  have e (x : Space) : fieldDiv (Y ∘ back k) x = k⁻¹ * fieldDiv Y (back k x) :=
    Dilation.div k Y x
  simp_rw [e]
  rw [integral_const_mul,spatial p m (fieldDiv Y),smul_eq_mul]
  field_simp

theorem areas (p : 0 < k) (m : MeasurableSet D) :
    perValues (region k D) = (k^2) • perValues D := by
  ext z
  constructor
  · rintro ⟨F,c,h,b,rfl⟩
    let Y : Space → Space := fun x => F (k • x)
    have e : Y ∘ back k = F := by
      funext x
      simp [Y,back,smul_inv_smul₀ p.ne']
    refine ⟨_,⟨Y,c.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Space => k • x)),
      h.comp_homeomorph (Homeomorph.smulOfNeZero k p.ne' : Space ≃ₜ Space),
      fun _ => b _,rfl⟩,?_⟩
    dsimp only
    rw [smul_eq_mul,← divergence p m Y,e]
  rintro ⟨_,⟨F,c,h,b,rfl⟩,rfl⟩
  exact ⟨F ∘ back k,c.comp (by unfold back; fun_prop),
    h.comp_homeomorph (Homeomorph.smulOfNeZero k⁻¹ (by positivity) : Space ≃ₜ Space),
    fun _ => b _,divergence p m F⟩

theorem surface (p : 0 < k) (m : MeasurableSet D) :
    perimeter (region k D) = k^2 * perimeter D := by
  rw [perimeter,areas p m,Real.sSup_smul_of_nonneg (sq_nonneg k),smul_eq_mul,perimeter]

/-- A reference permittivity divided by k gives the physical Gauss
reading at the original permittivity on every enlarged cut. -/
theorem electric (p : 0 < k) {U : ℝ → Set Space} {r : ℝ} (m : MeasurableSet (U r))
    (ε : ℝ) (ρ : ℝ → Space → ℝ) (t : ℝ) :
    Cuts.electric (fun j => region k (U j)) ε (channel k k⁻¹ ρ) r t =
      Cuts.electric U (ε/k) ρ r (t/k) / k := by
  simp only [Cuts.electric,amount p m,surface p m]
  rw [show ε * (k^2 * perimeter (U r)) = k^2 * (ε * perimeter (U r)) by ring,
    mul_div_mul_left _ _ (by positivity : k^2 ≠ 0),div_div]
  congr 1
  field_simp

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
