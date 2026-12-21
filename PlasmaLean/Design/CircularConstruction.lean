/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Selection
public import PlasmaLean.Theory.Circular.Seed
public import PlasmaLean.Design.CircularVacuum

/-!
# A single circular vacuum candidate with controlled integral jets

The higher-order baseline callbacks may inspect the complete polynomial
from all earlier stages. No value is assumed for any of those baselines.
The resulting equations are for the response integrals; neither KAM nor
the identification with nonlinear Poincaré jets is assumed or proved here.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open Harmonic PolynomialField Control Vacuum Design.RationalStellarator Polynomial Real
open FourierJet (ray)
open Set

/-- A correction starts above all seed data. -/
def Higher (p : Poly) : Prop :=
  ∀ t : ℝ, (∀ i ≤ 2, (ray t (eval 0 p)).coeff i = 0) ∧
    (∀ i ≤ 1, (ray t (eval 0 (derivative p))).coeff i = 0)

/-- Higher terms do not alter the seed. -/
theorem preserve {p q : Poly} (h : Seed.Fits p) (hq : Higher q) :
    Seed.Fits (p+q) := by
  intro t
  obtain ⟨f,g⟩ := hq t
  simpa only [map_add,eval_add,coeff_add, f 0 (by norm_num),f 1 (by norm_num),
    f 2 le_rfl,g 0 (by norm_num),g 1 le_rfl,add_zero] using h t

/-- Laplace's equation is preserved under addition of the controls. -/
theorem harmonic_add {p q : Poly} (hp : IsHarmonic p) (hq : IsHarmonic q) :
    IsHarmonic (p+q) := by
  intro n
  simp only [map_add,coeff_add,lap]
  have a := hp n
  have b := hq n
  unfold lap at a b
  linear_combination a + b

/-- Every degree at least three can be added while retaining the seed. -/
theorem high_addition (j : ℕ) (h : 2 ≤ j) (p : Program) : Higher (addition j p) := by
  intro t
  obtain ⟨_,f,g⟩ := addition_jets j p t
  constructor
  · intro i hi
    rw [f i (by omega),ite_eq_right (by omega)]
  · intro i hi
    rw [g i (by omega),ite_eq_right (by omega)]

/-- The magnetic twist control also preserves the seed. -/
theorem high_fourth (k : ℝ) : Higher (fourth k) := by
  intro t
  obtain ⟨_,f,g⟩ := fourth_jets k t
  constructor
  · intro i hi
    rw [f i (by omega),ite_eq_right (by omega)]
  · intro i hi
    rw [g i (by omega),ite_eq_right (by omega)]

/-- Sum of the seed and three polynomial controls. -/
def assemble (b : Poly) (p : Program) (k : ℝ) (q : Program) : Poly :=
  b + addition 2 p + fourth k + addition 4 q

/-- Real vacuum equations off the z-axis and the five Cauchy data,
simultaneously for every choice of the three controls. -/
theorem field_and_seed {b : Poly} (hb : IsHarmonic b) (hf : Seed.Fits b)
    (p : Program) (k : ℝ) (q : Program) :
    let P := assemble b p k q
    IsHarmonic P ∧ Seed.Fits P ∧ VacuumField domain ((2:ℝ) • toroidal + field P) := by
  have h := harmonic_add (harmonic_add (harmonic_add hb (addition_jets 2 p 0).1)
    (fourth_jets k 0).1) (addition_jets 4 q 0).1
  exact ⟨h, preserve (preserve (preserve hf (high_addition 2 le_rfl p))
    (high_fourth k)) (high_addition 4 (by norm_num) q), toroidal_vacuum 2 _ h⟩


open Rotation

/-- The concrete low-frequency model has a common zero of the two
first-response components. At this same angle the three successive
controls realize the desired model coefficients for arbitrary initial
quadratic and twist baselines evaluated on the respective partial fields. -/
theorem construct :
    ∃ (b : Poly), IsHarmonic b ∧ Seed.Fits b ∧
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ,
      response 3 (5/2) omega 2 θ 1 0 = 0 ∧ response 3 (5/2) omega 2 θ 0 1 = 0 ∧
      ∀ (base : Poly → Quad) (mag bounce : Poly → ℝ),
        ∃ (p : Program) (k : ℝ) (q : Program),
        let P := assemble b p k q
        IsHarmonic P ∧ Seed.Fits P ∧ VacuumField domain ((2:ℝ) • toroidal + field P) ∧
        base b + quadratic θ s p = ((-1,0,-1) : Quad) ∧ (k = 0 ∨ k = 1) ∧
        mag (b + addition 2 p) + k * magneticSlope (5/2) omega ≠ 0 ∧
        bounce (b + addition 2 p + fourth k) + quartic θ s q = 1 := by
  obtain ⟨b,hb,hf⟩ := Seed.seed
  obtain ⟨θ,hθ,s,hs,z₁,z₂,h⟩ := select_programs
  refine ⟨b,hb,hf,θ,hθ,s,hs,z₁,z₂,?_⟩
  intro base mag bounce
  obtain ⟨p,k,q,hc⟩ := h (base b) (fun p => mag (b + addition 2 p))
    (fun p k => bounce (b + addition 2 p + fourth k))
  obtain ⟨h₀,h₁,h₂⟩ := field_and_seed hb hf p k q
  exact ⟨p,k,q,h₀,h₁,h₂,hc⟩

end PlasmaLean.Circular.Construction
