/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallExactFrame

/-! # Quadratic improvement for the distance between two translated curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem wall_distance {M γ ε s : ℝ} (hm : 2 ≤ M) (pg : 0 < γ)
    (pe' : 0 ≤ ε) (sm : ε ≤ 1/4) (ps : 0 < s) (us : s ≤ 1)
    (small : M*pinCost ε γ s ≤ 1/4) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {P : Angles → Angles} {X Y : ℂ → Angles} {a w : Angles}
      {Ω b e J R σ δ : ℝ},
      (∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖) → Irrational (Ω/(2*π)) →
      CanonicalData P X Ω b M ε e J R → s < b → 0 < σ → σ ≤ 1 → 2*σ < b →
      RealPair a → Y 0 = X 0 → (∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ Y z) →
      Periods P Y (fun _ => 1) → Reality P Y (fun _ => 1) →
      (∀ z : ℂ, |z.im| < b → P (X z)+a = X (z+Ω)) →
      (∀ z : ℂ, |z.im| < b → P (Y z)+w = Y (z+Ω)) →
      (∀ z : ℂ, |z.im| < b → ‖Y z-X z‖ ≤ δ) → δ ≤ R →
      ∀ z : ℂ, |z.im| < b-2*σ → ‖Y z-X z‖ ≤ wallMove M K*J*δ^2/σ^21 := by
  have one : 1 ≤ M := by linarith
  obtain ⟨K,hk,cost⟩ := translation_cost one pg pe'
  refine ⟨K,hk,?_⟩
  intro P X Y a w Ω b e J R σ δ lb irr h ls p u lt ra pin hol per real eqX eqY close fits
  obtain ⟨U,V,D,bu,bv,bd,ru,rv,rd,au,av,lo,sl⟩ :=
    translation_slopes (ps.trans ls) sm hm h.hol h.periods.curve h.real.curve h.slope Ω
  obtain ⟨bf,bg,rf,rg⟩ := h.difference_bands (ps.trans ls) hol per real close fits
  obtain ⟨f,g,fr⟩ := h.exact_frame ra eqX
  obtain ⟨be,bx⟩ := h.based_difference hol per pin
  have diff := fun z hz => translated_difference fr h.regular hz (eqX z hz) (eqY z hz)
  obtain ⟨_,_,bound⟩ := translated_bound (c := (w-a).1) (d := (w-a).2) pg lb bf bg
    h.bands.2.2 bu bv bd rf rg (h.real.torsion_real Ω) ru rv rd au av lo ps us ls small
    irr p u lt be bx
    (fun z hz => by rw [(sl z hz).1,(sl z hz).2.1]; exact (diff z hz).1)
    (fun z hz => by rw [(sl z hz).2.2.1,(sl z hz).1]; exact (diff z hz).2)
  have pj := h.pj
  obtain ⟨_,cy,cx⟩ := cost (2*M^4*(J*δ^2)) σ (by positivity) p u
  intro z hz
  have sub : |z.im| < b := by linarith
  obtain ⟨by',bx'⟩ := bound z hz
  have bnd : ‖deltaFrame X Y z‖ ≤ K*(2*M^4*(J*δ^2))/σ^21 := by
    rw [Prod.norm_def]
    exact max_le (bx'.trans cx) (by'.trans cy)
  have m := (moving X (fun _ => 1) z).le_of_opNorm_le (h.moving_bound sub) (deltaFrame X Y z)
  unfold moving deltaFrame at m
  rw [basis_components (h.regular z sub) one_ne_zero] at m
  exact m.trans ((mul_le_mul_of_nonneg_left bnd (by positivity : 0 ≤ 2*M^2)).trans_eq
    (by unfold wallMove; ring))

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
