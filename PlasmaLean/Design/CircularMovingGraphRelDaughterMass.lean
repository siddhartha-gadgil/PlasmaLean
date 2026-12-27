/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterInverse

/-! # Global momentum coordinates for each reaction product -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

open Collision

/-- Invariant incoming mass as a function of centred deuteron momentum. -/
def centreMass (l : Space) := Collision.H D l + Collision.H T (-l)

/-- Uniform lower bound even at vanishing relative momentum. -/
theorem centreMass_ge (l : Space) : M ≤ centreMass l := by
  have a (m : ℝ) (p : 0 < m) (y : Space) : m ≤ Collision.H m y := by
    rw [Collision.H]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  exact add_le_add (a D positive.1 l) (a T positive.2.1 (-l))

/-- The invariant mass is positive on the entire centre space. -/
theorem centreMass_pos (l : Space) : 0 < centreMass l :=
  M_pos.trans_le (centreMass_ge l)

/-- The reaction is exothermic, so neither product momentum reaches its
threshold singularity at any incoming momentum. -/
theorem exothermic {W : ℝ} (b : M ≤ W) :
    A < h W ∧ N < W - h W := by
  have k := masses
  have a : A + N < W := by
    linarith only [b,k.2.2.1.1,k.2.2.2.1.2,k.2.2.2.2.2]
  have p := M_pos.trans_le b
  have d : 0 < 2*W := by positivity
  have r : N < W-A := by linarith only [a]
  have t : A < W-N := by linarith only [a]
  constructor
  · apply (lt_div_iff₀ d).mpr
    linarith only [pow_lt_pow_left₀ r positive.2.2.2.le (by norm_num : (2:ℕ) ≠ 0)]
  · rw [lt_sub_comm]
    apply (div_lt_iff₀ d).mpr
    linarith only [pow_lt_pow_left₀ t positive.2.2.1.le (by norm_num : (2:ℕ) ≠ 0)]

/-- The square root giving either centred momentum magnitude has positive argument. -/
theorem centre_gap {W : ℝ} (b : M ≤ W) : 0 < h W ^ 2 - A^2 :=
  sub_pos.mpr (pow_lt_pow_left₀ (exothermic b).1 positive.2.2.1.le (by norm_num))

/-- The common centred momentum, extended smoothly off the unit sphere. -/
def centred (l d : Space) := kstar (centreMass l) • d

/-- The two boosts use the exact massive product energies, globally. -/
theorem centre_shell (l : Space) (d : Direction) :
    Collision.H A (centred l d) = h (centreMass l) ∧
    Collision.H N (-centred l d) = centreMass l - h (centreMass l) := by
  let W := centreMass l
  have t := centreMass_ge l
  have w := centreMass_pos l
  have u : ‖(d : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp d.property
  have e : h W * (2*W) = W^2 + A^2 - N^2 :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) w).ne'
  have r : ‖centred l d‖^2 = h W ^ 2 - A^2 := by
    rw [centred,norm_smul,u,mul_one,Real.norm_eq_abs,sq_abs,kstar,
      Real.sq_sqrt (centre_gap t).le]
  obtain ⟨i,j⟩ := exothermic t
  change Collision.H A _ = h W ∧ Collision.H N _ = W - h W
  constructor
  · apply (sq_eq_sq₀ (H_pos positive.2.2.1 _).le (positive.2.2.1.trans i).le).mp
    rw [H_sq,r]
    ring
  · apply (sq_eq_sq₀ (H_pos positive.2.2.2 _).le (positive.2.2.2.trans j).le).mp
    rw [H_sq,norm_neg,r]
    linarith only [e]

/-- Smooth dependence of the invariant mass on the centre variable. -/
theorem smooth_centreMass : ContDiff ℝ ∞ centreMass :=
  (smooth_H contDiff_const contDiff_id (fun _ => positive.1)).add
    (smooth_H contDiff_const contDiff_id.neg (fun _ => positive.2.1))

/-- Smoothness of the extended product momentum, even at zero centre variable. -/
theorem smooth_centred : ContDiff ℝ ∞ (Function.uncurry centred) := by
  have a : ContDiff ℝ ∞ (fun l => h (centreMass l)) :=
    (((smooth_centreMass.pow 2).add contDiff_const).sub contDiff_const).div
      (contDiff_const.mul smooth_centreMass)
      (fun l => (mul_pos (by norm_num) (centreMass_pos l)).ne')
  have b : ContDiff ℝ ∞ (fun l => kstar (centreMass l)) :=
    ((a.pow 2).sub contDiff_const).sqrt (fun l => (centre_gap (centreMass_ge l)).ne')
  exact (b.comp contDiff_fst).smul contDiff_snd

/-- Data for a massive boosted product. The angular variable has a smooth
extension to the ambient space and is restricted to the sphere only in the law. -/
structure ProductChart (out : Space × Space → Direction → Space) where
  mass : ℝ
  pos : 0 < mass
  w : Space → Space → Space
  smooth : ContDiff ℝ ∞ (Function.uncurry w)
  realize : ∀ (z : Space × Space) (d : Direction), out (toLab z) d =
    (centerFrame z).momentum (Collision.H mass (w z.2 d)) (w z.2 d)

/-- Physical helium chart. -/
def heliumChart : ProductChart alpha where
  mass := A
  pos := positive.2.2.1
  w := centred
  smooth := smooth_centred
  realize z d := by
    unfold alpha
    simp only [boosted_frame,(centre_shell z.2 d).1]
    rfl

/-- Physical neutron chart, using the opposite momentum of the same emission. -/
def neutronChart : ProductChart neutron where
  mass := N
  pos := positive.2.2.2
  w := fun l d => -centred l d
  smooth := smooth_centred.neg
  realize z d := by
    unfold neutron
    simp only [boosted_frame,(centre_shell z.2 d).2]
    rfl

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
