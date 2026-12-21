/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Control
public import PlasmaLean.Theory.Circular.FourierJet
public import Mathlib.Tactic.LinearCombination

/-!
# Realizing finite controls by Cartesian harmonic polynomials

The instructions of a control are cosine powers with phases, two real
polarizations, addition and scaling. They specify the two Cauchy jets
of a transverse harmonic addition. Neither a delta impulse nor an infinite
angular series is needed.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Control
open Set Real MeasureTheory Harmonic FourierJet Polynomial

/-- A finite trigonometric control and its two polarizations. -/
inductive Program
  | zero
  | atom (A B s : ℝ) (n : ℕ)
  | plus (p q : Program)
  | scale (c : ℝ) (p : Program)

namespace Program
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear response evaluated on a finite control. -/
def value (θ : ℝ) (g : ℝ → ℝ → ℝ → E) : Program → E
  | zero => 0
  | atom A B s n => ∫ t in Icc (-θ) θ, (1 + cos (t-s)) ^ n • g A B t
  | plus p q => value θ g p + value θ g q
  | scale c p => c • value θ g p

/-- The output span consists entirely of finite realizable programs. -/
theorem finite {θ : ℝ} {g : ℝ → ℝ → ℝ → E} {y : E} (h : y ∈ outputs θ g) :
    ∃ p : Program, value θ g p = y := by
  unfold outputs at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A,B,s,n,rfl⟩ := hx
    exact ⟨atom A B s n,rfl⟩
  | zero => exact ⟨zero,rfl⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨p,rfl⟩ := hp
    obtain ⟨q,rfl⟩ := hq
    exact ⟨plus p q,rfl⟩
  | smul c _ _ hp =>
    obtain ⟨p,rfl⟩ := hp
    exact ⟨scale c p,rfl⟩

/-- Angular amplitude of the real (false) or imaginary (true) harmonic. -/
def amp (i : Bool) (t : ℝ) : Program → ℝ
  | zero => 0
  | atom A B s n => (if i then B else A) * (1 + cos (t-s))^n
  | plus p q => amp i t p + amp i t q
  | scale c p => c * amp i t p

/-- Polynomial lift of each angular amplitude, using Cartesian coordinates. -/
def lift (i : Bool) : Program → Plane ℝ
  | zero => 0
  | atom A B s n => MvPolynomial.C (if i then B else A) *
      (1 + (MvPolynomial.X 0 * MvPolynomial.C (cos s) +
        MvPolynomial.X 1 * MvPolynomial.C (sin s)))^n
  | plus p q => lift i p + lift i q
  | scale c p => MvPolynomial.C c * lift i p

/-- The lift agrees with the control on the unit circle. -/
theorem lift_eq (p : Program) (i : Bool) (t : ℝ) :
    (ray t (lift i p)).eval 0 = amp i t p := by
  induction p with
  | zero => simp [lift,amp]
  | atom A B s n =>
    simp [lift,amp,ray, cos_sub]
  | plus p q hp hq => rw [lift,map_add,eval_add,hp,hq,amp]
  | scale c p hp =>
    rw [lift,map_mul,eval_mul,hp,amp]
    simp [ray,MvPolynomial.eval₂Hom_C]

end Program

/-- Multiply a circle coefficient by ((R²-1)/2)^j. -/
def radial (j : ℕ) (p : Plane ℝ) : Plane ℝ :=
  p * (MvPolynomial.C (1/2 : ℝ) * shift)^j

/-- The radial correction starts at the desired Taylor order. -/
theorem radial_coeff (t : ℝ) (p : Plane ℝ) {i j : ℕ} (h : i ≤ j) :
    (ray t (radial j p)).coeff i = if i = j then (ray t p).eval 0 else 0 := by
  have he : ray t (MvPolynomial.C (1/2 : ℝ) * shift) =
      (1 + C (1/2 : ℝ) * X) * X := by
    rw [map_mul,ray_shift,ray,MvPolynomial.eval₂Hom_C]
    have two : 2 * C (1/2 : ℝ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    linear_combination X * two
  rw [radial,map_mul,map_pow,he,mul_pow,← mul_assoc,coeff_mul_X_pow']
  rcases h.eq_or_lt with rfl|hlt
  · simp [coeff_zero_eq_eval_zero]
  · simp [hlt.ne,not_le.mpr hlt]


/-- Realize the two leading Cauchy coefficients of degree j+1 in one
harmonic polynomial. Higher coefficients are retained for the next stage. -/
def correction (j : ℕ) (A B : Plane ℝ) : Polynomial (Plane ℝ) :=
  Harmonic.extend (radial (j+1) A) (radial j B)

/-- Leading coefficients, including all the lower-order zeros. -/
theorem correction_jets (j : ℕ) (A B : Plane ℝ) (t : ℝ) :
    IsHarmonic (correction j A B) ∧
    (∀ i ≤ j+1, (ray t (eval 0 (correction j A B))).coeff i =
      if i = j+1 then (ray t A).eval 0 else 0) ∧
    (∀ i ≤ j, (ray t (eval 0 (derivative (correction j A B)))).coeff i =
      if i = j then (ray t B).eval 0 else 0) := by
  unfold correction
  rw [(initial ..).1,(initial ..).2]
  exact ⟨harmonic _ _,fun _ h => radial_coeff t A h,fun _ h => radial_coeff t B h⟩

/-- A normalized polarization A Re(z^d)/d + B Im(z^d)/d has radial
trace A/d and normal derivative coefficient B. Here d=j+1. -/
def addition (j : ℕ) (p : Program) : Polynomial (Plane ℝ) :=
  correction j (MvPolynomial.C ((j:ℝ)+1)⁻¹ * p.lift false) (p.lift true)

/-- Both amplitudes of a program occur in the prescribed Taylor layers. -/
theorem addition_jets (j : ℕ) (p : Program) (t : ℝ) :
    IsHarmonic (addition j p) ∧
    (∀ i ≤ j+1, (ray t (eval 0 (addition j p))).coeff i =
      if i = j+1 then ((j:ℝ)+1)⁻¹ * p.amp false t else 0) ∧
    (∀ i ≤ j, (ray t (eval 0 (derivative (addition j p)))).coeff i =
      if i = j then p.amp true t else 0) := by
  have h := correction_jets j (MvPolynomial.C ((j:ℝ)+1)⁻¹ * p.lift false) (p.lift true) t
  rw [map_mul,eval_mul,p.lift_eq,p.lift_eq] at h
  have he (c : ℝ) : (ray t (MvPolynomial.C c)).eval 0 = c := by simp [ray]
  rw [he] at h
  exact h

/-- Fourth control with magnetic twist at n=3. -/
def fourth (k : ℝ) : Polynomial (Plane ℝ) :=
  let b := (MvPolynomial.C (2:ℝ) - MvPolynomial.X (0 : Fin 2))
  correction 3 (MvPolynomial.C k * b^2 * (basis 12).2)
    (MvPolynomial.C (-4*k) * b^2 * (basis 12).1)

/-- The phase i exp(-12it) has real coefficient sin(12t) and
imaginary coefficient cos(12t), with a minus sign on Im(z^4). -/
theorem fourth_jets (k t : ℝ) :
    IsHarmonic (fourth k) ∧
    (∀ i ≤ 4, (ray t (eval 0 (fourth k))).coeff i =
      if i = 4 then k*(2-cos t)^2*sin (12*t) else 0) ∧
    (∀ i ≤ 3, (ray t (eval 0 (derivative (fourth k)))).coeff i =
      if i = 3 then -4*k*(2-cos t)^2*cos (12*t) else 0) := by
  let b := (MvPolynomial.C (2:ℝ) - MvPolynomial.X (0 : Fin 2))
  have h := correction_jets 3 (MvPolynomial.C k * b^2 * (basis 12).2)
    (MvPolynomial.C (-4*k) * b^2 * (basis 12).1) t
  have hb : (ray t b).eval 0 = 2-cos t := by
    unfold b
    rw [map_sub,eval_sub]
    simp [ray]
  have he (c : ℝ) : (ray t (MvPolynomial.C c)).eval 0 = c := by simp [ray]
  simp only [map_mul (ray t),map_pow (ray t),eval_mul,eval_pow,hb,he,(ray_basis t 12).1,
    (ray_basis t 12).2,eval_add,eval_one,eval_X,eval_C,add_zero,one_pow,mul_one,
    Nat.cast_ofNat] at h
  exact h


end PlasmaLean.Circular.Control
