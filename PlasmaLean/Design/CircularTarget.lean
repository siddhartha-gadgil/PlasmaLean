/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularConstruction
public import PlasmaLean.Design.CircularVelocity
public import PlasmaLean.Design.CircularStrength
public import PlasmaLean.Theory.Circular.Linear
public import PlasmaLean.Theory.Circular.Variation
public import PlasmaLean.Theory.Circular.Pairing

/-!
# Circular vacuum field and response selection

The axis, field equations, linearized ODE and integral selection are
unconditional. Relating the response to an actual moving-mirror action
requires the indicated regular family. The two twist equations are
integral-model statements, not a KAM certificate.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Control Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis

/-- Linearized field-line solutions in physical offsets from the unit circle. -/
def displacement (x y t : ℝ) : ℝ × ℝ := (Linear.R x y t, Linear.Z x y t)

/-- The explicit solution solves the variational equation with the *actual*
directional derivative of the toroidal-angle velocity of the constructed field. -/
theorem linearized {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p) (x y t : ℝ) :
    HasDerivAt (displacement x y)
      (deriv (fun ε => velocity p t (ε * Linear.R x y t) (ε * Linear.Z x y t)) 0) t := by
  rw [(velocity_deriv hh hp ..).deriv]
  obtain ⟨dr,dz⟩ := Linear.physical x y t
  exact dr.prodMk dz

/-- Every direction has zero response at a common cancellation angle. -/
theorem all_directions {θ : ℝ} (ht : θ ∈ Ioo 0 π)
    (hz : response 3 (5/2) omega 2 θ 1 0 = 0) (x y : ℝ) :
    response 3 (5/2) omega 2 θ x y = 0 := by
  have f := integrable_response 3 (5/2) omega 1 0 θ ht
  have g := integrable_response 3 (5/2) omega 0 1 θ ht
  have h : response 3 (5/2) omega 2 θ x y =
      x * response 3 (5/2) omega 2 θ 1 0 + y * response 3 (5/2) omega 2 θ 0 1 := by
    unfold response
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (f.const_mul _) (g.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [X,u,v]
    ring
  rw [h,hz,vertical,mul_zero,mul_zero,add_zero]

/-- Vacuum field, axis, nonresonant linear equation and prescribed integral
responses for a single Cartesian polynomial. The first two nonlinear baselines
are allowed to inspect the seed and the complete cubic stage respectively;
the final baseline may inspect all earlier corrections. -/
theorem circular_target :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ,
      (∀ x y, response 3 (5/2) omega 2 θ x y = 0) ∧
      ∀ (base : Poly → Quad) (mag bounce : Poly → ℝ),
        ∃ (b : Poly) (p : Program) (k : ℝ) (q : Program),
        let P := assemble b p k q
        IsHarmonic P ∧ Seed.Fits P ∧ VacuumField domain (target P) ∧
        Function.Periodic circle (2*π) ∧
        (∀ t, circle t ∈ domain ∧ ‖target P (circle t)‖ = 2-cos t ∧
          HasDerivAt circle (‖target P (circle t)‖⁻¹ • target P (circle t)) t) ∧
        (∀ x y, displacement x y 0 = (x,y) ∧
          (∀ t, HasDerivAt (displacement x y)
            (deriv (fun ε => velocity P t (ε * Linear.R x y t) (ε * Linear.Z x y t)) 0) t) ∧
          (∀ m : ℕ, m ≠ 0 → displacement x y (m*(2*π)) = (x,y) → x = 0 ∧ y = 0)) ∧
        base b + quadratic θ s p = ((-1,0,-1) : Quad) ∧ (k = 0 ∨ k = 1) ∧
        mag (b + addition 2 p) + k * magneticSlope (5/2) omega ≠ 0 ∧
        bounce (b + addition 2 p + fourth k) + quartic θ s q = 1 := by
  obtain ⟨b,_,_,θ,hθ,s,hs,hz,_,select⟩ := construct
  refine ⟨θ,hθ,s,hs,all_directions hθ hz,?_⟩
  intro base mag bounce
  obtain ⟨p,k,q,hh,hp,hv,hc⟩ := select base mag bounce
  refine ⟨b,p,k,q,hh,hp,hv,(orbit hp).1,
    fun t => ⟨circle_mem t,axis_strength hp t,(orbit hp).2 t⟩,?_,hc⟩
  intro x y
  refine ⟨Prod.ext (Linear.start x y).1 (Linear.start x y).2,linearized hh hp x y,?_⟩
  intro m hm eq
  exact Linear.aperiodic hm (congrArg Prod.fst eq) (congrArg Prod.snd eq)


/-- Field strength for a family in cylindrical position coordinates. -/
def strengthAt (p : Poly) (R Z : ℝ → ℝ → ℝ) (e t : ℝ) : ℝ :=
  ‖target p (R e t • circle t + Z e t • coordVec 2)‖

/-- Arclength density for radius R and angular slopes U,V. -/
def lengthAt (R U V : ℝ → ℝ → ℝ) (e t : ℝ) : ℝ :=
  ‖R e t • tangent t + U e t • circle t + V e t • coordVec 2‖

open Variation

/-- At the selected angle the genuine moving-endpoint action is stationary
for every family with the explicit linear displacement and the given
regularity and root factorization. No derivative of the action is assumed. -/
theorem stationary {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p)
    {θ : ℝ} (ht : θ ∈ Ioo 0 π) (hz : response 3 (5/2) omega 2 θ 1 0 = 0)
    (x y : ℝ) {R Z U V : ℝ → ℝ → ℝ} {k l : ℝ → ℝ} {dk dl r : ℝ}
    (hr : 0 < r) (hk : HasDerivAt k dk 0) (hl : HasDerivAt l dl 0)
    (hk0 : k 0 = 1) (hl0 : l 0 = 0)
    (axis : ∀ t ∈ Ioo (-θ) θ, R 0 t = 1 ∧ Z 0 t = 0 ∧ U 0 t = 0 ∧ V 0 t = 0)
    (var : ∀ t ∈ Ioo (-θ) θ,
      HasDerivAt (fun e => R e t) (Linear.R x y t) 0 ∧
      HasDerivAt (fun e => Z e t) (Linear.Z x y t) 0 ∧
      DifferentiableAt ℝ (fun e => U e t) 0 ∧ DifferentiableAt ℝ (fun e => V e t) 0)
    (h : Factored (density (strengthAt p R Z) (lengthAt R U V) (2-cos θ)) k l (-θ) θ r)
    (diff : ∀ t ∈ Ioo (-θ) θ, DifferentiableAt ℝ
      (Function.uncurry (density (strengthAt p R Z) (lengthAt R U V) (2-cos θ))) (0,t)) :
    HasDerivAt (fun e => ∫ t in (k e*(-θ)+l e)..(k e*θ+l e),
      lengthAt R U V e t * √(2-cos θ-strengthAt p R Z e t)) 0 0 := by
  have dv (t : ℝ) (hmem : t ∈ Ioo (-θ) θ) :=
    cylindrical_variations hh hp t (R := fun e => R e t) (Z := fun e => Z e t)
      (U := fun e => U e t) (V := fun e => V e t)
      (axis t hmem).1 (axis t hmem).2.1 (axis t hmem).2.2.1 (axis t hmem).2.2.2
      (var t hmem).1 (var t hmem).2.1 (var t hmem).2.2.1.hasDerivAt
      (var t hmem).2.2.2.hasDerivAt
  have b (t : ℝ) (hm : t ∈ Ioo (-θ) θ) :
      strengthAt p R Z 0 t = 2-cos t ∧ lengthAt R U V 0 t = 1 := by
    obtain ⟨hR,hZ,hU,hV⟩ := axis t hm
    have ht' : ‖tangent t‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three,tangent,coordVec,sin_sq_add_cos_sq]
    have ht1 : ‖tangent t‖ = 1 := by nlinarith [norm_nonneg (tangent t)]
    simp [strengthAt,lengthAt,hR,hZ,hU,hV,ht1,axis_strength hp]
  have hder := Variation.circular h ht hr hk hl hk0 hl0 diff b
    (fun t hm => (dv t hm).1) (fun t hm => (dv t hm).2)
    (integrable_response 3 (5/2) omega x y θ ht)
  rwa [all_directions ht hz] at hder

/-- The selected quadratic model is strictly negative away from zero.
Its change is realized by an actual solution of the driven variational
equation for every chosen transverse direction. -/
theorem negative_response {θ s : ℝ} (ht : θ ∈ Ioo 0 π)
    (hz : response 3 (5/2) omega 2 θ 1 0 = 0) {p : Program} {base : Quad}
    (tuned : base + quadratic θ s p = ((-1,0,-1) : Quad))
    (x y : ℝ) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ X₀ Y₀ : ℝ → ℝ, X₀ 0 = 0 ∧ Y₀ 0 = 0 ∧
      (∀ t, Driven X₀ Y₀ (fun z => (normalizedForce p s x y z).1)
        (fun z => (normalizedForce p s x y z).2) t) ∧
      form base x y + (∫ t in -θ..θ, weight 2 θ t * X₀ t) = -(x^2+y^2) ∧
      form base x y + (∫ t in -θ..θ, weight 2 θ t * X₀ t) < 0 := by
  obtain ⟨X₀,Y₀,hx,hy,hf,hq⟩ := quadratic_realized ht hz s x y p
  refine ⟨X₀,Y₀,hx,hy,hf,?_⟩
  have eq : form base x y + form (quadratic θ s p) x y = -(x^2+y^2) := by
    calc
      _ = form (base + quadratic θ s p) x y := by simp [form]; ring
      _ = _ := by rw [tuned]; simp [form]; ring
  rw [← hq,eq]
  refine ⟨rfl,neg_lt_zero.mpr ?_⟩
  rcases hne with hx' | hy' <;> positivity

end PlasmaLean.Circular.Construction
