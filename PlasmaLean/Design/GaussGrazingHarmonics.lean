/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic

/-!
# Winding of the highest grazing harmonic as a function of the Gauss normal

The poles of the sphere orient a fixed ambient axial rotation oppositely.
A cylinder of unit frames joins these two loops. Homotopy invariance of
the actual circle winding number rules out a continuous nonvanishing phase
of nonzero weight. An alternative proof starts from a finite-order fiber
loop in the fundamental group. The surface geodesic transport and the
Fourier transformation law for the normalized coefficient are inputs from
N-367 and N-369.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GaussGrazingHarmonics
open unitInterval

/-- A circle-valued map kills the winding of any finite-order loop.
For the spherical frame bundle the fiber loop has order two. -/
theorem winding_of_torsion {X : Type*} [TopologicalSpace X] {p : ℝ}
    [Fact (0 < p)] (F : C(X, AddCircle p)) {x : X} (γ : FundamentalGroup X x)
    (torsion : IsOfFinOrder γ) :
    AddCircle.windingNumber (FundamentalGroup.map F x γ) = 0 := by
  let hom := (AddCircle.windingNumberIso (F x)).toMonoidHom.comp (FundamentalGroup.map F x)
  have h := (hom.isOfFinOrder torsion).eq_one'
  exact congrArg Multiplicative.toAdd h

/-- It suffices that the square of the fiber loop contracts in its frame
space. No presentation of the entire fundamental group is required. -/
theorem winding_of_square {X : Type*} [TopologicalSpace X] {p : ℝ}
    [Fact (0 < p)] (F : C(X, AddCircle p)) {x : X} (γ : FundamentalGroup X x)
    (contract : γ ^ 2 = 1) :
    AddCircle.windingNumber (FundamentalGroup.map F x γ) = 0 :=
  winding_of_torsion F γ (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, contract⟩)

/-- Subtract the moving basepoint of a cylinder of circle-valued loops.
Its endpoint windings must agree. -/
theorem cylinder_degree {p : ℝ} [Fact (0 < p)] (H : C(I × I, AddCircle p))
    (periodic : ∀ s, H (s, 1) = H (s, 0)) {d₀ d₁ : ℤ}
    (north : ∀ t, H (0, t) - H (0, 0) = AddCircle.zsmulLoop p 0 d₀ t)
    (south : ∀ t, H (1, t) - H (1, 0) = AddCircle.zsmulLoop p 0 d₁ t) :
    d₀ = d₁ := by
  let hom : (AddCircle.zsmulLoop p 0 d₀).Homotopy (AddCircle.zsmulLoop p 0 d₁) :=
    { toFun := fun st => H st - H (st.1, 0)
      continuous_toFun := by fun_prop
      map_zero_left := north
      map_one_left := south
      prop' := by
        intro s t ht
        rcases ht with h | h
        · subst t
          simp
        · rw [Set.mem_singleton_iff] at h
          subst t
          simp [periodic] }
  have classes := Path.Homotopic.Quotient.eq.mpr ⟨hom⟩
  have winds := congrArg (fun q => AddCircle.windingNumber (FundamentalGroup.fromPath q)) classes
  simpa only [FundamentalGroup.fromPath, AddCircle.windingNumber_zsmulLoop] using winds

/-- Cartesian coordinates of a normal and a unit tangent, with the usual
Euclidean inner product. -/
abbrev Vec := ℝ × ℝ × ℝ

def dot (x y : Vec) : ℝ := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

abbrev UnitFrame := {q : Vec × Vec // dot q.1 q.1 = 1 ∧ dot q.2 q.2 = 1 ∧ dot q.1 q.2 = 0}

/-- Rotate the meridian frame ((sin φ,0,cos φ),(0,1,0)) about the ambient
vertical axis through angle θ. The first vector is the sphere normal. -/
def rotatingFrame (φ θ : ℝ) : UnitFrame :=
  ⟨((Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ),
    (-Real.sin θ, Real.cos θ, 0)), by
      dsimp [dot]
      constructor
      · nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq θ,
          congrArg (fun a : ℝ => Real.sin φ ^ 2 * a) (Real.sin_sq_add_cos_sq θ)]
      constructor
      · nlinarith [Real.sin_sq_add_cos_sq θ]
      · ring⟩

/-- The explicit continuous cylinder lies in the sphere's unit frame
bundle for all parameter values, including the poles. -/
def frameCylinder : C(I × I, UnitFrame) where
  toFun st := rotatingFrame (Real.pi * st.1) (2 * Real.pi * st.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

theorem frame_periodic (s : I) : frameCylinder (s, 1) = frameCylinder (s, 0) := by
  apply Subtype.ext
  simp [frameCylinder, rotatingFrame, Real.sin_two_pi, Real.cos_two_pi]

/-- The same oriented ambient circle of tangent vectors is traced at both
poles. Their normals are opposite, hence the intrinsic rotations reverse. -/
theorem pole_frames (t : I) :
    (frameCylinder (0, t)).val = ((0, 0, 1),
      (-Real.sin (2 * Real.pi * t), Real.cos (2 * Real.pi * t), 0)) ∧
    (frameCylinder (1, t)).val = ((0, 0, -1),
      (-Real.sin (2 * Real.pi * t), Real.cos (2 * Real.pi * t), 0)) := by
  simp [frameCylinder, rotatingFrame]

/-- A global phase on the sphere frame bundle cannot transform with
nonzero weight. The two endpoint identities are the Fourier covariance
law restricted to the two poles, with their intrinsic orientations. -/
theorem frame_weight_zero {p : ℝ} [Fact (0 < p)] (F : C(UnitFrame, AddCircle p)) {d : ℤ}
    (north : ∀ t, F (frameCylinder (0, t)) - F (frameCylinder (0, 0)) =
      AddCircle.zsmulLoop p 0 d t)
    (south : ∀ t, F (frameCylinder (1, t)) - F (frameCylinder (1, 0)) =
      AddCircle.zsmulLoop p 0 (-d) t) : d = 0 := by
  have h := cylinder_degree (F.comp frameCylinder) (fun s => congrArg F (frame_periodic s))
    north south
  omega

/-- The phase of a nowhere-zero continuous coefficient, normalized to a
complex unit. -/
def coefficientPhase {X : Type*} [TopologicalSpace X] (A : C(X, ℂ))
    (nz : ∀ x, A x ≠ 0) : C(X, Circle) where
  toFun x := ⟨A x / (‖A x‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    simp [norm_ne_zero_iff.mpr (nz x)])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply A.continuous.div (Complex.continuous_ofReal.comp A.continuous.norm)
    intro x
    simpa using norm_ne_zero_iff.mpr (nz x)

/-- A complex weight-d coefficient has a zero on the concrete sphere
frame bundle. It suffices to check the two pole rotation laws. -/
theorem coefficient_zero (A : C(UnitFrame, ℂ)) {d : ℤ} (weight : d ≠ 0)
    (north : ∀ t, A (frameCylinder (0, t)) =
      (AddCircle.toCircle (AddCircle.zsmulLoop 1 0 d t) : ℂ) * A (frameCylinder (0, 0)))
    (south : ∀ t, A (frameCylinder (1, t)) =
      (AddCircle.toCircle (AddCircle.zsmulLoop 1 0 (-d) t) : ℂ) * A (frameCylinder (1, 0))) :
    ∃ x, A x = 0 := by
  by_contra! nz
  let U := coefficientPhase A nz
  let e := AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)
  let F : C(UnitFrame, AddCircle (1 : ℝ)) :=
    ⟨fun x => e.symm (U x), e.symm.continuous.comp U.continuous⟩
  have reconstruct (x : UnitFrame) : AddCircle.toCircle (F x) = U x := by
    rw [← AddCircle.homeomorphCircle_apply (by norm_num : (1 : ℝ) ≠ 0)]
    exact e.apply_symm_apply _
  have response {x y : UnitFrame} (u : AddCircle (1 : ℝ))
      (rotation : A x = (AddCircle.toCircle u : ℂ) * A y) : F x - F y = u := by
    apply sub_eq_iff_eq_add.mpr
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_add, reconstruct, reconstruct]
    apply Circle.ext
    change A x / (‖A x‖ : ℂ) = (AddCircle.toCircle u : ℂ) * (A y / (‖A y‖ : ℂ))
    rw [rotation, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  exact weight (frame_weight_zero F (fun t => response _ (north t))
    (fun t => response _ (south t)))

/-- Transfer coefficient zeros and survivors through a surjective Gauss
map. A nowhere-zero positive conformal factor times a constant cannot
give their pulled-back magnitudes. -/
theorem gauss_transfer {W S : Type*} (N : W → S) (onto : Function.Surjective N)
    (amplitude : S → ℝ) (vanishes : ∃ n, amplitude n = 0)
    (survives : ∃ n, amplitude n ≠ 0) (scale : W → ℝ) (pos : ∀ x, 0 < scale x) :
    ¬ ∃ c : ℝ, ∀ x, amplitude (N x) = c * scale x := by
  rintro ⟨c, formula⟩
  obtain ⟨n₀, h₀⟩ := vanishes
  obtain ⟨n₁, h₁⟩ := survives
  obtain ⟨x₀, rfl⟩ := onto n₀
  obtain ⟨x₁, rfl⟩ := onto n₁
  have hc : c = 0 := (mul_eq_zero.mp ((formula x₀).symm.trans h₀)).resolve_right (pos x₀).ne'
  exact h₁ (by simp [formula x₁, hc])

/-- A top harmonic that descends to a law of the Gauss normal is
incompatible with the torus top-mode formula whenever it is nontrivial.
The coefficient modulus is independent of the choice of unit tangent. -/
theorem descended_harmonic_obstruction {W S : Type*} (N : W → S)
    (onto : Function.Surjective N) (normal : UnitFrame → S) (A : C(UnitFrame, ℂ))
    (amplitude : S → ℝ) (fiber : ∀ q, ‖A q‖ = amplitude (normal q))
    (survives : ∃ q, A q ≠ 0) {d : ℤ} (weight : d ≠ 0)
    (north : ∀ t, A (frameCylinder (0, t)) =
      (AddCircle.toCircle (AddCircle.zsmulLoop 1 0 d t) : ℂ) * A (frameCylinder (0, 0)))
    (south : ∀ t, A (frameCylinder (1, t)) =
      (AddCircle.toCircle (AddCircle.zsmulLoop 1 0 (-d) t) : ℂ) * A (frameCylinder (1, 0)))
    (scale : W → ℝ) (pos : ∀ x, 0 < scale x) :
    ¬ ∃ c : ℝ, ∀ x, amplitude (N x) = c * scale x := by
  obtain ⟨q₀, h₀⟩ := coefficient_zero A weight north south
  obtain ⟨q₁, h₁⟩ := survives
  apply gauss_transfer N onto amplitude _ _ scale pos
  · exact ⟨normal q₀, by rw [← fiber, h₀, norm_zero]⟩
  · exact ⟨normal q₁, by rw [← fiber]; exact norm_ne_zero_iff.mpr h₁⟩

end PlasmaLean.Design.GaussGrazingHarmonics
