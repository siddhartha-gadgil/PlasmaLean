/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothReturn

/-! # The magnetic return is a local homeomorphism at the axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Real Set Harmonic
open scoped Topology

/-- The weighted Jacobian identity gives determinant one on the axis.
The inverse function theorem then supplies a local inverse to the
actual section map. -/
theorem local_return {p : Poly} (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ e : OpenPartialHomeomorph Plane Plane, (0:Plane) ∈ e.source ∧ e 0 = 0 ∧
      EqOn e g.returnMap e.source := by
  have r0 : g.returnMap 0 = 0 := g.zero _ ⟨neg_le_self (by positivity),le_rfl⟩
  have det := (g.weighted_det hh hp).self_of_nhds.2
  rw [r0,weight_axis hp,one_mul] at det
  let L := fderiv ℝ g.returnMap 0
  have hd : IsUnit L.toLinearMap.det := by
    change IsUnit (fderiv ℝ g.returnMap 0).det
    rw [det]
    exact isUnit_one
  let E := (LinearMap.equivOfIsUnitDet hd).toContinuousLinearEquiv
  have he : (E : Plane →L[ℝ] Plane) = L := by
    apply ContinuousLinearMap.ext
    intro z
    exact LinearMap.equivOfIsUnitDet_apply hd z
  have hs : HasStrictFDerivAt g.returnMap (E : Plane →L[ℝ] Plane) 0 := by
    rw [he]
    have c := g.return_smooth hh hp 1
    exact c.hasStrictFDerivAt (c.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  exact ⟨hs.toOpenPartialHomeomorph g.returnMap,hs.mem_toOpenPartialHomeomorph_source,
    r0,fun _ _ => rfl⟩

end PlasmaLean.Circular.Construction.Flow
