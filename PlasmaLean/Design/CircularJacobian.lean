/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularVariation
public import PlasmaLean.Design.CircularFluxTransport
public import PlasmaLean.Design.CircularReturnInjective
public import PlasmaLean.Theory.Circular.Liouville

/-! # The magnetic section density and the determinant of the actual return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

def weight (p : Poly) (z : Plane) := density p 0 z.1 z.2

theorem weight_cont (hh : IsHarmonic p) :
    ContinuousOn (weight p) {z | 0 < 1+z.1} := by
  intro z hz
  have h := (flux_smooth hh 0 z.1 z.2 hz).1.continuousAt
  exact (h.comp (x := z) (f := fun w : Plane => ((0:ℝ),w)) (by fun_prop)).continuousWithinAt

theorem weight_axis (hp : Seed.Fits p) : weight p 0 = 1 := by
  norm_num [weight,density,angular,position,axis_field hp,tangent,coordVec]

/-- The Jacobian is taken at the actual launch, including off-axis points.
The same section density occurs on both sides by periodicity. -/
theorem weighted_det (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ᶠ z in 𝓝 (0:Plane), DifferentiableAt ℝ g.returnMap z ∧
      weight p (g.returnMap z) * (fderiv ℝ g.returnMap z).det = weight p z := by
  have hT : 0 ≤ 2*π := by positivity
  filter_upwards [g.variation hh hp hT,g.solution] with z var sol
  obtain ⟨J,hj,hf,hd⟩ := var
  change HasFDerivAt g.returnMap (J (2*π)) z at hf
  refine ⟨hf.differentiableAt,?_⟩
  rw [hf.fderiv]
  let d := fun t => density p t (g.u z t).1 (g.u z t).2
  let F := fun t => d t * (J t).det
  have der (t : ℝ) (ht : t ∈ Icc 0 (2*π)) : HasDerivAt F 0 t := by
    have ht' : t ∈ Icc (-(2*π)) (2*π) := ⟨(neg_nonpos.mpr hT).trans ht.1,ht.2⟩
    obtain ⟨hu,hx,ha⟩ := sol.2 t ht'
    have h := density_deriv hh hu hx (lt_trans (by norm_num) ha) (hd t ht').1
    exact FlowVariation.liouville (hd t ht').2 h
  have b := (convex_Icc (0:ℝ) (2*π)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (der t ht).hasDerivWithinAt) (C := 0) (by simp)
    (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
  rw [zero_mul] at b
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm b (norm_nonneg _)))
  have det : (ContinuousLinearMap.id ℝ Plane).det = 1 := LinearMap.det_id
  simpa [det,F,d,density_period,sol.1,hj,weight,returnMap] using eq

end PlasmaLean.Circular.Construction.Flow
