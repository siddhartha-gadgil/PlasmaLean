/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularHeatMargins
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Steady operation with prescribed inverse-square heat losses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Heat

open Fusion DTPlasma Filter

/-- The two heat equations at constant temperature, with the loss coefficients
and the peak concentration factor supplied by the thermal model. -/
def Steady (sv : ℝ → ℝ) (V W S U Z A B : ℝ) : Prop :=
  let R := (core V).bremsPower 10
  let H := (edge W).bremsPower 0.1
  let P := (core V).fusionPower sv 10
  let D := 0.9*(core V).alphaPower sv 10
  PhysicalPlasma (core V) ∧ pressure (core V) 10 = pressure (edge W) 0.1 ∧
  0 < pressure (core V) 10 ∧ 0 < A ∧ 0 < B ∧ A+B < 0.2*R ∧
  D+A-R-U = 0 ∧ B+U-H-Z = 0 ∧
  P-D+R+H+Z = P+A+B ∧ 4.79*R < P ∧
  ∀ q : ℝ, q ≤ 4*(P+A+B)/S → q < 1e5 ∧ 300+q/5000 < 320

theorem steady_of_losses {sv : ℝ → ℝ} {V W S U Z : ℝ}
    (pv : 0 < V) (pw : 0 < W) (small : W ≤ 1e-5*V) (area : 4*V ≤ S)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22)
    (pu : 0 < U) (pz : 0 < Z)
    (u : U < min ((edge W).bremsPower 0.1 / 2) (0.01*(core V).bremsPower 10))
    (z : Z < 0.01*(core V).bremsPower 10) :
    ∃ A B, Steady sv V W S U Z A B := by
  obtain ⟨pr,r,al,ah,pl,ph⟩ := power_margins pv lo hi
  obtain ⟨he,le⟩ := radiation pw small
  obtain ⟨u₁,u₂⟩ := lt_min_iff.mp u
  refine ⟨(core V).bremsPower 10+U-0.9*(core V).alphaPower sv 10,
    (edge W).bremsPower 0.1+Z-U,core_physical pv,(equal_pressure V W).1,
    (equal_pressure V W).2,?_,?_,?_,by ring,by ring,by ring,pl,?_⟩
  · linarith only [ah,pr,pu]
  · linarith only [he,u₁,pz]
  · linarith only [al,pr,le,z,u₂]
  · intro q hq
    have lim : q < 1e5 := by
      apply lt_of_le_of_lt hq
      rw [div_lt_iff₀ (show 0 < S by linarith only [pv,area])]
      linarith only [ph,al,le,z,r,pv,area]
    exact ⟨lim,by linarith⟩

theorem steady_large_field {sv : ℝ → ℝ} {V W C D : ℝ}
    (pv : 0 < V) (pw : 0 < W) (small : W ≤ 1e-5*V)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22) (pc : 0 < C) (pd : 0 < D) :
    ∀ᶠ L : ℝ in atTop, ∀ S : ℝ, 4*V ≤ S → ∃ A B, Steady sv V W S (C/L^2) (D/L^2) A B := by
  have pr := (power_margins pv lo hi).1
  have pe := (radiation pw small).1
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (C / min ((edge W).bremsPower 0.1 / 2) (0.01*(core V).bremsPower 10)),
    eventually_gt_atTop (D / (0.01*(core V).bremsPower 10)),eventually_gt_atTop (1:ℝ)] with L pl u z l
  intro S area
  have ll : L < L^2 := by nlinarith
  apply steady_of_losses pv pw small area lo hi (by positivity) (by positivity)
  · rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (u.trans ll)
  · rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (z.trans ll)

end PlasmaLean.Circular.Heat
