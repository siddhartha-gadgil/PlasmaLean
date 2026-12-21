/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAmbipolar

/-! # Fusion alpha contributions to the two charge currents and heat law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.AlphaCurrent

open Filter Set Heat Fusion DTPlasma Renewal Ambipolar
open scoped Topology

/-- The alpha terms are nonnegative and, on the adverse sides, bounded
by the available thermal margins. -/
structure FaceData (l : ℝ) (F G P Q : Pair → ℝ) : Prop where
  thermal : Signs l F G
  inner : ContinuousOn P (box l)
  outer : ContinuousOn Q (box l)
  pos : ∀ z ∈ box l, 0 ≤ P z ∧ 0 ≤ Q z
  right : ∀ z ∈ box l, z.1 = l → P z ≤ -F z
  top : ∀ u ∈ Icc (-l) l, Q (u, 3*l) ≤ -G (u, 3*l)

theorem total_signs {l : ℝ} {F G P Q : Pair → ℝ} (h : FaceData l F G P Q) :
    Signs l (fun z => F z + P z) (fun z => G z + Q z) := by
  have hw := neg_le_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h.thermal.radius)
  refine ⟨h.thermal.radius,h.thermal.inner.add h.inner,h.thermal.outer.add h.outer,?_,?_,?_,?_⟩
  · exact fun z hz x => add_nonneg (h.thermal.left z hz x) (h.pos z hz).1
  · intro z hz x
    linarith only [h.right z hz x]
  · intro u hu
    exact add_nonneg (h.thermal.bottom u hu) (h.pos _ ⟨hu,left_mem_Icc.mpr hw⟩).2
  · intro u hu
    linarith only [h.top u hu]

/-- Signed rates after summing all streams. A is positive charge born
in the core, balanced there by consumption of the two fuel ions. -/
theorem ports {A C E W : ℝ} (charge : C+E+W = A)
    (inner : A-C = 0) (outer : W = 0) : C = A ∧ E = 0 ∧ W = 0 := by
  exact ⟨by linarith,by linarith,outer⟩

/-- Base alpha power P, work X and Y, drag deposits C and D, remaining
kinetic power R. The handling fraction h is charged to the core. -/
theorem residual {P X Y C D R h : ℝ} (balance : P+X+Y = C+D+R) :
    (1-(0.95-h))*P + (X-C+0.95*P) + (Y-D) = R+h*P := by
  linarith

def corrected (B Δ : ℝ → Pair → ℝ) (s : ℝ) (z : Pair) :=
  B s z + Real.log s * Δ s z

def Small (L : ℝ → ℝ) (Δ : ℝ → Pair → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ s in atTop, ∀ z ∈ box (L s), |Δ s z| ≤ C*(Real.log s^3/s)

theorem heat_error {L a : ℝ → ℝ} {E : ℝ} {B D Δ : ℝ → Pair → ℝ}
    (u : Uniform L E B D a) (h : Small L Δ) : Uniform L E (corrected B Δ) D a := by
  obtain ⟨pos,C,hc⟩ := u
  obtain ⟨K,hk⟩ := h
  refine ⟨pos,C+K,?_⟩
  filter_upwards [hc,hk,eventually_gt_atTop (1:ℝ)] with s c k hs
  intro z hz
  obtain ⟨lo,hi,bd⟩ := c z hz
  refine ⟨lo,hi,?_⟩
  have p := Real.log_pos hs
  have t := abs_add_le (B s z) (Real.log s * Δ s z)
  rw [abs_mul,abs_of_pos p] at t
  unfold corrected
  have m := mul_le_mul_of_nonneg_left (k z hz) p.le
  rw [show Real.log s * (K * (Real.log s ^ 3 / s)) = K * (Real.log s ^ 4 / s) by ring] at m
  rw [add_mul]
  linarith only [t,bd,m]

theorem power_shift (E B D a Δ : ℝ) {s : ℝ} (hs : 1 < s) :
    power E (B+Real.log s*Δ) D a s = power E B D a s + s^2*Δ := by
  have p := Real.log_pos hs
  unfold power debit
  field_simp
  ring

theorem combined {sv N M d Q L a b : ℝ → ℝ}
    {B G D R f g p q δ η : ℝ → Pair → ℝ} {V W r S : ℝ}
    (pv : 0 < V) (pw : 0 < W) (pr : 0 < r) (small : r^2*W ≤ 1e-5*V)
    (area : 4*V ≤ S)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22)
    (cost : ∀ᶠ s in atTop, 0 ≤ d s ∧ d s ≤ 175)
    (tn : Tendsto (fun s => N s / s^2) atTop (𝓝 0))
    (tm : Tendsto (fun s => M s / s^2) atTop (𝓝 0))
    (tq : Tendsto (fun s => Q s / s^2) atTop (𝓝 0))
    (sign : ∀ᶠ s in atTop, FaceData (L s) (f s) (g s) (p s) (q s))
    (ec : Small L δ) (ee : Small L η)
    {E F : ℝ} (cc : Uniform L E B D a) (ce : Uniform L F G R b) (U Z : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∃ z ∈ box (L s), f s z + p s z = 0 ∧ g s z + q s z = 0 ∧
      ∃ X Y, ScaledSteady sv V W r S s U Z
      (N s + power E (corrected B δ s z) (D s z) (a s) s)
      (M s + power F (corrected G η s z) (R s z) (b s) s) (0.95-d s/3500) X Y ∧
      23*(X+Y+Q s) < (dilate (core V) s).fusionPower sv 10 := by
  have dep : ∀ᶠ s in atTop, 0.9 ≤ 0.95-d s/3500 ∧ 0.95-d s/3500 ≤ 1 := by
    filter_upwards [cost] with s h
    constructor <;> linarith [h.1,h.2]
  exact Ambipolar.joint pv pw pr small area lo hi dep tn tm tq
    (sign.mono fun _ h => total_signs h) (heat_error cc ec) (heat_error ce ee) U Z

end PlasmaLean.Circular.AlphaCurrent
