/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Finite trigonometric control of a transverse action jet

For an integrable response kernel on a proper arc, its value at any interior
continuity point is in the actual finite span of cosine-power responses.
This permits jumps elsewhere (notably at the launch section). We use this
to prove two-point control of the quadratic action and quartic twist.
The kernel formula is input, not a derivation from guiding-centre dynamics.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Control
open Set Real MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite real linear combinations of response integrals for two harmonic
polarizations with envelope (1 + cos(t-s))^n. -/
def outputs (θ : ℝ) (g : ℝ → ℝ → ℝ → E) : Submodule ℝ E :=
  Submodule.span ℝ {v | ∃ (A B s : ℝ) (n : ℕ),
    (∫ t in Icc (-θ) θ, (1 + cos (t-s)) ^ n • g A B t) = v}

/-- Integrable throughout the arc and continuous at the chosen pulse centre. -/
def AtPulse (θ s : ℝ) (g : ℝ → ℝ → ℝ → E) : Prop :=
  s ∈ Ioo (-θ) θ ∧ ∀ A B, IntegrableOn (g A B) (Icc (-θ) θ) volume ∧
    ContinuousAt (g A B) s

/-- Exact reachability of the point response, not just approximation.
Finite dimensionality closes the span of the actual polynomial controls. -/
theorem pulse {θ s : ℝ} {g : ℝ → ℝ → ℝ → E} (short : θ < π)
    (h : AtPulse θ s g) (A B : ℝ) : g A B s ∈ outputs θ g := by
  let c := fun t : ℝ => 1 + cos (t-s)
  have lt : ∀ y ∈ Icc (-θ) θ, y ≠ s → c y < c s := by
    intro y hy ne
    have hp : 0 < |y-s| := abs_pos.mpr (sub_ne_zero.mpr ne)
    have hl : |y-s| < 2 * π := abs_lt.mpr
      ⟨by linarith [hy.1, h.1.2], by linarith [hy.2, h.1.1]⟩
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < |y-s| / 2 by linarith) (by linarith)
    simp only [c, sub_self, cos_zero, add_lt_add_iff_left]
    rw [← cos_abs, ← mul_div_cancel₀ |y-s| (show (2 : ℝ) ≠ 0 by norm_num), cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (|y-s| / 2)]
  have := FiniteDimensional.completeSpace ℝ E
  have conv := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_integrableOn
    isCompact_Icc (show ContinuousOn c (Icc (-θ) θ) by unfold c; fun_prop)
    lt (fun x _ => by unfold c; linarith [neg_one_le_cos (x-s)])
    (by simp [c]) (subset_closure (by rw [interior_Icc]; exact h.1))
    (h.2 A B).1 (h.2 A B).2.continuousWithinAt
  apply (outputs θ g).isClosed_of_finiteDimensional.mem_of_tendsto conv
  exact Filter.Eventually.of_forall fun n =>
    (outputs θ g).smul_mem _ (Submodule.subset_span ⟨A,B,s,n,rfl⟩)

/-- Quadratic coefficients in the convention a x² + 2 b xy + c y². -/
abbrev Quad := ℝ × ℝ × ℝ

/-- Linear transverse map in coordinates based at the first pulse. -/
structure Frame where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Frame
/-- First pulse coordinates. -/
def unit : Frame := ⟨1,0,0,1⟩

/-- Real part of the complex second moment, without its factor 1/2. -/
def r (L : Frame) := L.a^2 + L.b^2 - L.c^2 - L.d^2

/-- Imaginary part of the complex second moment, without its factor 1/2. -/
def i (L : Frame) := 2 * (L.a*L.c + L.b*L.d)

/-- Pullback of U (x²-y²) + V (2xy). -/
def pull (L : Frame) (U V : ℝ) : Quad :=
  (U*(L.a^2-L.c^2)+2*V*L.a*L.c,
   U*(L.a*L.b-L.c*L.d)+V*(L.a*L.d+L.b*L.c),
   U*(L.b^2-L.d^2)+2*V*L.b*L.d)

/-- One nonconformal transport supplies a missing trace direction. -/
theorem trace (L : Frame) (U V : ℝ) :
    (L.pull U V).1 + (L.pull U V).2.2 = U*L.r + V*L.i := by
  simp only [pull,r,i]
  ring

/-- Nonconformality gives a nonzero complex fourth moment on a circle. -/
theorem fourth_ne (L : Frame) (h : 0 < L.r^2 + L.i^2) :
    0 < (L.r^2 - L.i^2)^2 + (2*L.r*L.i)^2 := by
  rw [show (L.r^2 - L.i^2)^2 + (2*L.r*L.i)^2 = (L.r^2 + L.i^2)^2 by ring]
  exact pow_pos h _
end Frame

/-- Adjoint vector. Its contraction acts on the two coefficients of the
real and imaginary parts of z^d/d. -/
structure Row where
  p : ℝ
  q : ℝ

/-- Full-rank polarization response at a nonzero adjoint. -/
theorem Row.solve (v : Row) (hv : 0 < v.p^2 + v.q^2) (U V : ℝ) :
    ∃ A B : ℝ, v.p*A + v.q*B = U ∧ v.p*B - v.q*A = V := by
  refine ⟨(v.p*U-v.q*V)/(v.p^2+v.q^2), (v.q*U+v.p*V)/(v.p^2+v.q^2), ?_, ?_⟩ <;>
    field_simp <;> ring

/-- Quadratic response kernel for the two cubic polarizations. -/
def cubic (L : ℝ → Frame) (v : ℝ → Row) (A B t : ℝ) : Quad :=
  (L t).pull ((v t).p*A+(v t).q*B) ((v t).p*B-(v t).q*A)

/-- Averaged fourth-degree response kernel of the quintic polarizations. -/
def quintic (L : ℝ → Frame) (v : ℝ → Row) (A B t : ℝ) : ℝ :=
  3/8 * (((v t).p*A+(v t).q*B)*((L t).r^2-(L t).i^2) +
    ((v t).p*B-(v t).q*A)*(2*(L t).r*(L t).i))

variable {L : ℝ → Frame} {v : ℝ → Row} {θ s t : ℝ}

/-- Both harmonic quadratics pulled back by the pulse frame are reachable. -/
theorem pull_mem (short : θ < π) (hs : AtPulse θ s (cubic L v))
    (hv : 0 < (v s).p^2 + (v s).q^2) (U V : ℝ) :
    (L s).pull U V ∈ outputs θ (cubic L v) := by
  obtain ⟨A,B,h,k⟩ := (v s).solve hv U V
  simpa only [cubic, h, k] using pulse short hs A B

/-- A pair of nonconformally related pulse frames controls every quadratic,
with finite trigonometric coefficients on the original arc. -/
theorem quadratic_onto (short : θ < π) (hs : AtPulse θ s (cubic L v))
    (ht : AtPulse θ t (cubic L v)) (hs₀ : 0 < (v s).p^2 + (v s).q^2)
    (ht₀ : 0 < (v t).p^2 + (v t).q^2) (unit : L s = Frame.unit)
    (nc : 0 < (L t).r^2 + (L t).i^2) (Q : Quad) :
    Q ∈ outputs θ (cubic L v) := by
  let R := (L t).pull (L t).r (L t).i
  have hR : 0 < R.1 + R.2.2 := by
    unfold R
    rw [Frame.trace, ← sq, ← sq]
    exact nc
  let z := (Q.1+Q.2.2)/(R.1+R.2.2)
  have hz : z*(R.1+R.2.2) = Q.1+Q.2.2 := div_mul_cancel₀ _ hR.ne'
  have m := pull_mem short hs hs₀ (Q.1-z*R.1) (Q.2.1-z*R.2.1)
  rw [unit] at m
  have e : Q = Frame.unit.pull (Q.1-z*R.1) (Q.2.1-z*R.2.1) + z • R := by
    ext <;> simp [Frame.unit, Frame.pull]; linarith
  rw [e]
  exact (outputs θ (cubic L v)).add_mem m
    ((outputs θ (cubic L v)).smul_mem z (pull_mem short ht ht₀ _ _))

/-- For a circular target Hessian the very same nonconformal frame controls
the averaged fourth-order coefficient independently. -/
theorem fourth_onto (short : θ < π) (ht : AtPulse θ t (quintic L v))
    (ht₀ : 0 < (v t).p^2 + (v t).q^2) (nc : 0 < (L t).r^2 + (L t).i^2)
    (target : ℝ) : target ∈ outputs θ (quintic L v) := by
  obtain ⟨A,B,h,k⟩ := (v t).solve ht₀ ((L t).r^2-(L t).i^2) (2*(L t).r*(L t).i)
  have hp : 0 < quintic L v A B t := by
    unfold quintic
    rw [h,k,← sq,← sq]
    exact mul_pos (by norm_num) ((L t).fourth_ne nc)
  have m := (outputs θ (quintic L v)).smul_mem (target / quintic L v A B t)
    (pulse short ht A B)
  rwa [smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at m

/-- The magnetic fourth-order resonant coefficient per unit amplitude,
with action squared divided out. -/
def magneticSlope (a w : ℝ) : ℝ := 2*π*(6*a^2/w^2)

/-- Triangular selection with arbitrary changes of the higher baselines
after each lower order has been fixed. The chosen submodule elements are
finite sums of actual integral responses. The magnetic amplitude is 0 or 1. -/
theorem joint (short : θ < π) (hs : AtPulse θ s (cubic L v))
    (ht : AtPulse θ t (cubic L v)) (hf : AtPulse θ t (quintic L v))
    (hs₀ : 0 < (v s).p^2 + (v s).q^2) (ht₀ : 0 < (v t).p^2 + (v t).q^2)
    (unit : L s = Frame.unit) (nc : 0 < (L t).r^2 + (L t).i^2)
    {a w : ℝ} (ha : a ≠ 0) (hw : w ≠ 0)
    (baseline : Quad) (mag : Quad → ℝ) (bounce : Quad → ℝ → ℝ) :
    ∃ q ∈ outputs θ (cubic L v), ∃ k : ℝ, ∃ z ∈ outputs θ (quintic L v),
      baseline + q = ((-1,0,-1) : Quad) ∧ (k = 0 ∨ k = 1) ∧
      mag q + k * magneticSlope a w ≠ 0 ∧ bounce q k + z = 1 := by
  let q := ((-1,0,-1) : Quad) - baseline
  have pick : ∃ k : ℝ, (k = 0 ∨ k = 1) ∧ mag q + k * magneticSlope a w ≠ 0 := by
    by_cases h : mag q = 0
    · refine ⟨1, Or.inr rfl, ?_⟩
      rw [h,zero_add,one_mul]
      unfold magneticSlope
      positivity
    · exact ⟨0, Or.inl rfl, by simpa⟩
  obtain ⟨k,hk,hmag⟩ := pick
  exact ⟨q, quadratic_onto short hs ht hs₀ ht₀ unit nc q, k, 1 - bounce q k,
    fourth_onto short hf ht₀ nc _, add_sub_cancel _ _, hk, hmag, add_sub_cancel _ _⟩

end PlasmaLean.Circular.Control
