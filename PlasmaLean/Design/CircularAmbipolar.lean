/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRenewal
public import PlasmaLean.Theory.Geometry.RectangleLevelCrossing

/-! # Two voltages for zero thermal charge currents and steady heat -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Ambipolar

open Filter Set Heat Fusion DTPlasma Renewal
open scoped Topology

abbrev Pair := ℝ × ℝ

def box (l : ℝ) := Icc (-l) l ×ˢ Icc (-(3*l)) (3*l)

/-- F and G count net outward charge at the inner and outer faces. -/
structure Signs (l : ℝ) (F G : Pair → ℝ) : Prop where
  radius : 0 ≤ l
  inner : ContinuousOn F (box l)
  outer : ContinuousOn G (box l)
  left : ∀ z ∈ box l, z.1 = -l → 0 ≤ F z
  right : ∀ z ∈ box l, z.1 = l → F z ≤ 0
  bottom : ∀ u ∈ Icc (-l) l, 0 ≤ G (u, -(3*l))
  top : ∀ u ∈ Icc (-l) l, G (u, 3*l) ≤ 0

theorem simultaneous {l : ℝ} {F G : Pair → ℝ} (h : Signs l F G) :
    ∃ z ∈ box l, F z = 0 ∧ G z = 0 := by
  have hl := neg_le_self h.radius
  have hw := neg_le_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h.radius)
  obtain ⟨K,_,conn,sub,zero,proj⟩ :=
    RectangleLevelCrossing.level_crossing (target := 0) hl hw
      (fun z => -G z) h.outer.neg
      (fun u hu => neg_nonpos.mpr (h.bottom u hu))
      (fun u hu => neg_nonneg.mpr (h.top u hu))
  obtain ⟨a,ha,xa⟩ := proj.symm ▸ left_mem_Icc.mpr hl
  obtain ⟨b,hb,xb⟩ := proj.symm ▸ right_mem_Icc.mpr hl
  obtain ⟨z,hz,hf⟩ := conn.isPreconnected.intermediate_value₂ hb ha
    (h.inner.mono sub) continuousOn_const (h.right b (sub hb) xb) (h.left a (sub ha) xa)
  exact ⟨z,sub hz,hf,neg_eq_zero.mp (zero z hz)⟩

def Uniform (L : ℝ → ℝ) (E : ℝ) (B D : ℝ → Pair → ℝ) (a : ℝ → ℝ) : Prop :=
  0 ≤ E ∧ ∃ C : ℝ, ∀ᶠ s in atTop, ∀ z ∈ box (L s), 0 ≤ a s ∧ a s ≤ 1 ∧
    |B s z| + |D s z-E| ≤ C * (Real.log s ^ 4 / s)

theorem restricted {L a : ℝ → ℝ} {E : ℝ} {B D : ℝ → Pair → ℝ}
    (h : Uniform L E B D a) {z : ℝ → Pair} (hz : ∀ᶠ s in atTop, z s ∈ box (L s)) :
    Control E (fun s => B s (z s)) (fun s => D s (z s)) a := by
  obtain ⟨p,C,k⟩ := h
  exact ⟨p,C,(k.and hz).mono fun s hs => hs.1 (z s) hs.2⟩

theorem joint {sv N M d Q L a b : ℝ → ℝ}
    {B G D R f g : ℝ → Pair → ℝ} {V W r S : ℝ}
    (pv : 0 < V) (pw : 0 < W) (pr : 0 < r) (small : r^2*W ≤ 1e-5*V)
    (area : 4*V ≤ S)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22)
    (dep : ∀ᶠ s in atTop, 0.9 ≤ d s ∧ d s ≤ 1)
    (tn : Tendsto (fun s => N s / s^2) atTop (𝓝 0))
    (tm : Tendsto (fun s => M s / s^2) atTop (𝓝 0))
    (tq : Tendsto (fun s => Q s / s^2) atTop (𝓝 0))
    (sign : ∀ᶠ s in atTop, Signs (L s) (f s) (g s))
    {E F : ℝ} (cc : Uniform L E B D a) (ce : Uniform L F G R b) (U Z : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∃ z ∈ box (L s), f s z = 0 ∧ g s z = 0 ∧
      ∃ X Y, ScaledSteady sv V W r S s U Z
      (N s + power E (B s z) (D s z) (a s) s)
      (M s + power F (G s z) (R s z) (b s) s) (d s) X Y ∧
      23*(X+Y+Q s) < (dilate (core V) s).fusionPower sv 10 := by
  classical
  let z : ℝ → Pair := fun s => if h : Signs (L s) (f s) (g s) then
    (simultaneous h).choose else (0,0)
  have ok : ∀ᶠ s in atTop, z s ∈ box (L s) ∧ f s (z s) = 0 ∧ g s (z s) = 0 := by
    filter_upwards [sign] with s h
    simp only [z, dite_eq_left h]
    exact (simultaneous h).choose_spec
  have hz := ok.mono fun _ h => h.1
  filter_upwards [ok, with_renewal pv pw pr small area lo hi dep tn tm tq
    (restricted cc hz) (restricted ce hz) U Z] with s k heat
  exact ⟨z s,k.1,k.2.1,k.2.2,heat⟩

end PlasmaLean.Circular.Ambipolar
