/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularThermalExit
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Spatial dilation in Maxwellian phase space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory Lorentz Fields

/-- Scale the three spatial coordinates, leaving the velocity unchanged. -/
def phaseScale (L : ℝ) (x : Phase) : Phase := ![L*x 0,L*x 1,L*x 2,x 3,x 4,x 5]

variable {L : ℝ}

/-- The spatial dilation acts linearly and bijectively on phase space. -/
def phaseEquiv (pl : 0 < L) : Phase ≃L[ℝ] Phase :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := phaseScale L
      invFun := phaseScale L⁻¹
      map_add' := by
        intro x y
        funext k
        fin_cases k <;> simp [phaseScale,mul_add]
      map_smul' := by
        intro a x
        funext k
        fin_cases k <;> simp [phaseScale,mul_left_comm]
      left_inv := by
        intro x
        funext k
        fin_cases k <;> simp [phaseScale,pl.ne']
      right_inv := by
        intro x
        funext k
        fin_cases k <;> simp [phaseScale,pl.ne'] }

/-- The spatial Jacobian is a common positive factor even for arbitrary
exit sets, which are not assumed measurable in the first-exit estimate. -/
theorem phase_measure (pl : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (β : ℝ) (en : Bool) (S : Set Phase),
      (ensemble (weight β en)).real ((phaseEquiv pl).symm ⁻¹' S) =
        c * (ensemble (weight β en)).real S := by
  let E := (phaseEquiv pl).symm
  let D := E.toLinearEquiv.toLinearMap
  have nd : LinearMap.det D ≠ 0 := (LinearEquiv.isUnit_det' E.toLinearEquiv).ne_zero
  let c := |(LinearMap.det D)⁻¹|
  have pc : 0 < c := abs_pos.mpr (inv_ne_zero nd)
  have change : Measure.map E volume = ENNReal.ofReal c • (volume : Measure Phase) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume nd
  have emb : MeasurableEmbedding E := E.toHomeomorph.measurableEmbedding
  refine ⟨c,pc,?_⟩
  intro β en S
  let w := weight β en ∘ speedSq
  have mw : Measurable w := (measurable_weight β en).comp
    (show Continuous speedSq by unfold speedSq; fun_prop).measurable
  have h : Measure.map E (volume.withDensity w) = (Measure.map E volume).withDensity w := by
    ext A hA
    rw [Measure.map_apply emb.measurable hA,withDensity_apply _ (emb.measurable hA),
      withDensity_apply _ hA,setLIntegral_map hA mw emb.measurable]
    rfl
  rw [change,withDensity_smul_measure] at h
  change ((volume.withDensity w) (E ⁻¹' S)).toReal = c * ((volume.withDensity w) S).toReal
  rw [← emb.map_apply,h,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal pc.le]

/-- Dilation in Cartesian coordinates agrees with Euclidean scalar multiplication. -/
theorem phase_position (L : ℝ) (x : Phase) :
    WithLp.toLp 2 (position (phaseScale L x)) = L • (WithLp.toLp 2 (position x) : Space) := by
  ext i
  fin_cases i <;> rfl

/-- The simultaneous time change by L cancels the Lorentz multiplier. -/
theorem phase_lorentz (pl : 0 < L) (a : ℝ) (B : Space → Space) (x : Phase) :
    L⁻¹ • phaseEquiv pl (lorentz (a*L) (cartField B) x) =
      lorentz (a*1) (cartField (fun y => B (L⁻¹ • y))) (phaseEquiv pl x) := by
  have eq : cartField (fun y => B (L⁻¹ • y)) (position (phaseScale L x)) =
      cartField B (position x) := by
    rw [cartField,phase_position,inv_smul_smul₀ pl.ne']
    rfl
  change L⁻¹ • phaseScale L (lorentz (a*L) (cartField B) x) =
    lorentz (a*1) (cartField (fun y => B (L⁻¹ • y))) (phaseScale L x)
  unfold position at eq
  unfold lorentz
  simp only [eq]
  funext i
  fin_cases i <;> simp [phaseScale,pl.ne'] <;> field_simp

end PlasmaLean.Circular.Liouville
