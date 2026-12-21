/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWidthConstruction
public import PlasmaLean.Theory.Contract.EmbeddedSurfaces

/-! # Zero loop current for the circular harmonic family -/

public section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Contract Fields Forms
open scoped RealInnerProductSpace

theorem scaled_potential (p : Poly) (L : ℝ) (x : Space) :
    HasFDerivAt (fun y => L * value p y) (innerSL ℝ (L • PolynomialField.field p x)) x := by
  refine ((((potential_smooth p).differentiable (by simp) x).hasFDerivAt).const_mul L).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change L * fderiv ℝ (value p) x v = ⟪L • PolynomialField.field p x,v⟫
  conv_lhs =>
    rw [show v = v 0 • coordVec 0 + v 1 • coordVec 1 + v 2 • coordVec 2 by
      ext i; fin_cases i <;> simp [coordVec]]
  rw [real_inner_smul_left]
  simp only [map_add,map_smul,smul_eq_mul,PolynomialField.gradient,PiLp.inner_apply,
    Fin.sum_univ_three,RCLike.inner_apply,conj_trivial]

theorem embedded_current {p : Poly} {μ₀ L ιmin : ℝ} {S : Set SurfaceData}
    (hh : IsHarmonic p) (hμ : 0 < μ₀) (_hL : 0 < L) (hι : 0 < ιmin) (hS : S.Nonempty)
    (tor : ∀ s ∈ S, IotaOnTorus (L • target p) s.R s.z s.iota)
    (emb : EmbeddedSurfaces S) (bound : ∀ s ∈ S, ιmin ≤ |s.iota|) :
    EmbeddedCurrentFreeTransform μ₀ (L • target p) S 0 ιmin := by
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  refine ⟨currentFreeTransform_of_potential (T := fun x => L • ((2:ℝ) • toroidal x))
    (g := fun x => L • PolynomialField.field p x) (Φ := fun x => L * value p x)
    hμ hS hι tor ?_ ?_ ?_ ?_ ?_ (fun s _ u => scaled_potential p L (s.loop u)) bound,emb⟩
  · intro s hs
    exact ((emb s hs).contDiff_R.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp
      (contDiff_id.prodMk contDiff_const)
  · intro s hs
    exact ((emb s hs).contDiff_z.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp
      (contDiff_id.prodMk contDiff_const)
  · intro s hs u
    have h : s.loop u ∈ domain := by
      have hp := (tor s hs).1.R_pos u s.φ₀
      change 0 < r2 (cylPoint (s.R u s.φ₀) s.φ₀ (s.z u s.φ₀))
      simp [r2,cylPoint,mul_pow,← mul_add,cos_sq_add_sin_sq,hp]
    exact continuousAt_const.smul ((vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds h)).continuousAt)
  · intro s _ u
    exact smul_add L ((2:ℝ) • toroidal (s.loop u)) (PolynomialField.field p (s.loop u))
  · intro x
    simp [toroidal]
    ring

end PlasmaLean.Circular.Construction
