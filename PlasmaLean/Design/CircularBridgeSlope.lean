/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBridgeInterval
public import PlasmaLean.Design.CircularBridgeBounds

/-! # Frequency bounds and pressure differentiation across the gaps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Bridge
variable {a γ R : ℝ} (d : Bridge a γ R)

def Ordered (S : Set ℝ) (l L : ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≤ y → l*(y-x) ≤ f y - f x ∧ f y - f x ≤ L*(y-x)

theorem Ordered.lip {S : Set ℝ} {l L : ℝ} {f : ℝ → ℝ}
    (ord : Ordered S l L f) (hl : 0 < l) :
    ∀ x ∈ S, ∀ y ∈ S, |f x-f y| ≤ L*dist x y := by
  have aux (x) (hx : x ∈ S) (y) (hy : y ∈ S) (le : x ≤ y) :
      |f y-f x| ≤ L*dist y x := by
    obtain ⟨low,high⟩ := ord x hx y hy le
    rw [abs_of_nonneg ((mul_nonneg hl.le (sub_nonneg.mpr le)).trans low),
      Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]
    exact high
  intro x hx y hy
  rcases le_total x y with le|le
  · rw [abs_sub_comm,dist_comm]
    exact aux x hx y hy le
  exact aux y hy x hx le

theorem Ordered.cont {S : Set ℝ} {l L : ℝ} {f : ℝ → ℝ}
    (ord : Ordered S l L f) (hl : 0 < l) (hL : 0 < L) : ContinuousOn f S := by
  apply LipschitzOnWith.continuousOn (K := ⟨L,hL.le⟩)
  exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.dist_eq (f x)]
    exact ord.lip hl x hx y hy

theorem order {b : ℝ → ℝ → ℝ} {t l L : ℝ}
    (ord : Ordered (patch a γ R) l L (fun x => b x t)) :
    Ordered (Icc (a-d.r) (a+d.r)) l L (fun x => d.extend b x t) := by
  intro x hx y hy le
  simp only [d.at_point b hx,d.at_point b hy]
  exact (d.pick x hx).slope (d.pick y hy) ord le

theorem diff {b g : ℝ → ℝ → ℝ} {t x : ℝ} (hx : x ∈ Icc (a-d.r) (a+d.r))
    (der : ∀ y ∈ patch a γ R, HasDerivAt (b y) (g y t) t) :
    HasDerivAt (d.extend b x) (d.extend g x t) t := by
  let e := d.pick x hx
  have h := ((der _ e.left).const_mul (1-e.weight)).add ((der _ e.right).const_mul e.weight)
  rw [show d.extend b x = fun s => e.eval (fun y => b y s) from funext (d.at_point b hx),
    d.at_point g hx]
  simpa [e,Bracket.eval,Pi.add_def] using! h

end Bridge

end PlasmaLean.Circular.CoilControl
