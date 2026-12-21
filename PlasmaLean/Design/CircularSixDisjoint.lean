/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixConstruction

/-! # Disjointness of lifted invariant curves with distinct rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open MeasureTheory

private theorem deviation_bound {Y : ℝ → Plane} (cy : Continuous Y)
    (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane)) :
    ∃ M : ℝ, ∀ t, |(Y t).1 - t| ≤ M := by
  let g := fun t => |(Y t).1 - t|
  have cg : Continuous g := (cy.fst.sub continuous_id).abs
  have pg : Function.Periodic g (2*π) := by
    intro t
    simp [g,dy]
  have cp : IsCompact (range g) := by
    rw [← pg.image_Icc two_pi_pos 0]
    exact isCompact_Icc.image cg
  obtain ⟨M,bd⟩ := cp.bddAbove
  exact ⟨M,fun t => bd (mem_range_self t)⟩

theorem disjoint_lifts {T : Plane → Plane} {Y Z : ℝ → Plane} {Ω ω : ℝ}
    (cy : Continuous Y) (cz : Continuous Z)
    (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane))
    (dz : ∀ t, Z (t+2*π) = Z t + ((2*π,0):Plane))
    (ry : ∀ t, T (Y t) = Y (t+Ω)) (rz : ∀ t, T (Z t) = Z (t+ω))
    (ne : ω ≠ Ω) : Disjoint (range Y) (range Z) := by
  obtain ⟨M,bm⟩ := deviation_bound cy dy
  obtain ⟨N,bn⟩ := deviation_bound cz dz
  rw [Set.disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,hit⟩
  have same (n : ℕ) : Z (b+n*ω) = Y (a+n*Ω) := by
    induction n with
    | zero => simpa using hit
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,← add_assoc,← add_assoc,← rz,← ry,ih]
  have gap := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt ((M+N+|a-b|) / |ω-Ω|)
  have big := (div_lt_iff₀ gap).mp hn
  have bound : |(n:ℝ)*(ω-Ω)| ≤ M+N+|a-b| := by
    have hy := abs_le.mp (bm (a+n*Ω))
    have hz := abs_le.mp (bn (b+n*ω))
    rw [same] at hz
    rw [abs_le]
    constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at bound
  exact big.not_ge bound

end PlasmaLean.Circular.Construction.Flow.Persist
