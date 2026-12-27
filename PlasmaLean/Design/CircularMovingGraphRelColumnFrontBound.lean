/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnFrontMass

/-! # Pointwise absorption of the radial weight and normal drift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Front
open Flight Flight.Species

variable {δ k σ η v T R U ε B : ℝ} {x : ℝ × ℝ} {ρ : Space → ℝ}
    {G : Phase → Space} {D : Phase → ℝ} {i : Fin 6} {y : Phase}

theorem probe_decay (k : ℝ) (s : |σ| = 1) (p : 0 < η) (d : 0 < δ)
    (h : 0 ≤ age σ η x) (m : |v| ≤ 1-δ) :
    fderiv ℝ (probe k σ η) x (1,v) ≤ (1-δ/η) * probe k σ η x := by
  have b := beta_pos x.2
  have a := profile_pos k (age σ η x)
  have j : deriv beta x.2 * v ≤ beta x.2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith : |v| ≤ 1)).trans
      (beta_slope x.2)
  have q : δ ≤ 1-σ*v := by
    have t := le_abs_self (σ*v)
    rw [abs_mul,s,one_mul] at t
    linarith
  have r : deriv (profile k) (age σ η x) * ((1-σ*v)/η) ≤
      -profile k (age σ η x) * (δ/η) :=
    (mul_le_mul_of_nonneg_right (profile_decay k h)
      (div_nonneg (d.le.trans q) p.le)).trans
      (mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right q p.le) (neg_nonpos.mpr a))
  rw [probe_deriv,probe]
  exact (add_le_add (mul_le_mul_of_nonneg_right j a)
    (mul_le_mul_of_nonneg_left r b.le)).trans_eq (by ring)

/-- Weighted absolute discrepancy on a strip containing both sides. -/
def band (k σ η : ℝ) (ρ : Space → ℝ) (D : Phase → ℝ) (y : Phase) :=
  if |y.1.1 - σ*y.1.2| ≤ k*η then beta y.1.2 * ρ y.2 * D y else 0

theorem front_bound (pk : 0 ≤ k) (s : |σ| = 1) (p : 0 < η) (d : 0 < δ)
    (e : 0 < ε) (w : Weight R ε U ρ)
    (small : 1+2*B/ε ≤ δ/(2*η)) (v : |velocity i y.2| ≤ 1-δ)
    (u : ‖G y‖ ≤ B) (pos : 0 ≤ D y)
    (off : -(k+1)*η ≤ y.1.1-σ*y.1.2 → y.1.1-σ*y.1.2 < 0 → D y = 0) :
    δ/(2*η)*exp (-k) * band k σ η ρ D y ≤ integrand i G D (probe k σ η) ρ y := by
  have b := beta_pos y.1.2
  have n := w.pos y.2
  have r := probe_pos k σ η y.1
  by_cases h : 0 ≤ y.1.1-σ*y.1.2
  · have z : 0 ≤ age σ η y.1 := div_nonneg h p.le
    have t := probe_decay k s p d z v
    have f := (le_abs_self _).trans (w.slope y.2 (G y))
    have j : fderiv ℝ ρ y.2 (G y) ≤ 2*B/ε * ρ y.2 :=
      f.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) e.le) n)
    have row : fderiv ℝ (probe k σ η) y.1 (1,velocity i y.2) * ρ y.2 +
        probe k σ η y.1 * fderiv ℝ ρ y.2 (G y) ≤
        -(δ/(2*η)) * (probe k σ η y.1 * ρ y.2) := by
      refine (add_le_add (mul_le_mul_of_nonneg_right t n)
        (mul_le_mul_of_nonneg_left j r)).trans ?_
      have a := mul_le_mul_of_nonneg_right small (mul_nonneg r n)
      rw [show δ/(2*η) = δ/η/2 by ring] at a ⊢
      linarith
    have m : exp (-k)*band k σ η ρ D y ≤ D y * (probe k σ η y.1 * ρ y.2) := by
      unfold band
      split
      · next hy =>
          have a := profile_lower z ((div_le_iff₀ p).mpr ((le_abs_self _).trans hy))
          unfold probe
          convert mul_le_mul_of_nonneg_right a (show 0 ≤ beta y.1.2 * ρ y.2 * D y by positivity)
            using 1
          ring
      rw [mul_zero]
      positivity
    rw [mul_assoc,integrand]
    exact (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ δ/(2*η))).trans
      (by linarith only [mul_le_mul_of_nonneg_left row pos])
  by_cases a : -η ≤ y.1.1-σ*y.1.2
  · simp [integrand,band,off (by nlinarith) (not_le.mp h)]
  have j := early k (show age σ η y.1 < -1 from (div_lt_iff₀ p).mpr (by linarith))
  have z : |y.1.1-σ*y.1.2| ≤ k*η → D y = 0 := by
    intro hz
    exact off (by linarith [(abs_le.mp hz).1]) (not_le.mp h)
  unfold band
  split
  · next h => simp [integrand,z h]
  simp [integrand,j.1,j.2]

end Front
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
