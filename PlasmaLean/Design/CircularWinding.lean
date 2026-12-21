/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PlasmaLean.Design.CircularScaledLosses

/-! # A closed thermoelectric winding with two constant-property legs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Winding

open Filter
open scoped Topology

variable {T b d L a k c ρ h x : ℝ}

/-- Angular distance x is measured from cold to hot on both legs. -/
def temp (T b d L x : ℝ) := T + b*x + d*x*(L-x)
def slope (b d L x : ℝ) := b + d*(L-2*x)
def potential (a h d L x : ℝ) := a*h*d*x*(L-x)
def flux (T b d L a k c x : ℝ) :=
  -a*c*temp T b d L x - k*slope b d L x

/-- Current coefficient h*c, Seebeck coefficient -h*a, h = ±1.
The physical tangential components divide by the cylindrical radius. -/
theorem leg (ohm : a*b = ρ*c) (joule : 2*k*d = ρ*c^2) (sgn : h^2 = 1) :
    HasDerivAt (temp T b d L) (slope b d L x) x ∧
    HasDerivAt (potential a h d L) (-(ρ*(h*c) - h*a*slope b d L x)) x ∧
    HasDerivAt (flux T b d L a k c)
      ((ρ*(h*c) - h*a*slope b d L x)*(h*c)) x := by
  have dt : HasDerivAt (temp T b d L) (slope b d L x) x := by
    unfold temp slope
    convert (((hasDerivAt_id' x).const_mul b).const_add T).add
      (((hasDerivAt_id' x).const_mul d).mul ((hasDerivAt_id' x).const_sub L)) using 1
    ring
  refine ⟨dt, ?_, ?_⟩
  · unfold potential slope
    convert ((hasDerivAt_id' x).const_mul (a*h*d)).mul
      ((hasDerivAt_id' x).const_sub L) using 1
    linear_combination h * ohm
  · have ds : HasDerivAt (slope b d L) (-2*d) x := by
      unfold slope
      convert ((((hasDerivAt_id' x).const_mul 2).const_sub L).const_mul d).const_add b using 1
      ring
    unfold flux
    convert (dt.const_mul (-a*c)).sub (ds.const_mul k) using 1
    linear_combination (ρ*c^2-a*c*slope b d L x)*sgn - joule

def load (T b L a k c ρ : ℝ) := 2*a*c*T + 2*k*b + L*ρ*c^2

theorem junctions (ohm : a*b = ρ*c) (joule : 2*k*d = ρ*c^2) :
    potential a h d L 0 = 0 ∧ potential a h d L L = 0 ∧
    -2*flux T b d L a k c 0 = load T b L a k c ρ ∧
    -2*flux T b d L a k c L = load T b L a k c ρ := by
  unfold potential flux load temp slope
  refine ⟨by ring, by ring, ?_, ?_⟩
  · linear_combination L * joule
  · linear_combination 2*c*L * ohm - L * joule

theorem between_baths (pd : 0 ≤ d) (low : d*L ≤ b) (hx : 0 ≤ x) (hl : x ≤ L) :
    T ≤ temp T b d L x ∧ temp T b d L x ≤ T+b*L := by
  have pb := (mul_nonneg pd (hx.trans hl)).trans low
  unfold temp
  constructor
  · linarith only [mul_nonneg pb hx, mul_nonneg (mul_nonneg pd hx) (sub_nonneg.mpr hl)]
  · have h := (mul_le_mul_of_nonneg_left hl pd).trans low
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]

theorem supply (M s : ℝ) (hs : 0 < s) :
    s^2*M*load T (b/s) L a k (c/s) ρ =
      s*(M*(2*a*c*T + 2*k*b)) + M*L*ρ*c^2 := by
  unfold load
  field_simp

theorem supply_limit (M : ℝ) :
    Tendsto (fun s : ℝ => s^2*M*load T (b/s) L a k (c/s) ρ / s^2) atTop (𝓝 0) := by
  have t₁ : Tendsto (fun s : ℝ => M*(2*a*c*T+2*k*b)/s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have t₂ : Tendsto (fun s : ℝ => M*L*ρ*c^2/s^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  rw [← zero_add (0:ℝ)]
  apply (t₁.add t₂).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [supply M s hs]
  field_simp

open Heat Fusion DTPlasma

/-- Charge the full hot junction heat as an additional input in watts.
No electrical conversion efficiency is asserted here. -/
theorem with_windings {sv N M d Q : ℝ → ℝ} {V W r S : ℝ}
    (pv : 0 < V) (pw : 0 < W) (pr : 0 < r) (small : r^2*W ≤ 1e-5*V)
    (area : 4*V ≤ S)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22)
    (dep : ∀ᶠ s in atTop, 0.9 ≤ d s ∧ d s ≤ 1)
    (tn : Tendsto (fun s => N s / s^2) atTop (𝓝 0))
    (tm : Tendsto (fun s => M s / s^2) atTop (𝓝 0))
    (tq : Tendsto (fun s => Q s / s^2) atTop (𝓝 0)) (U Z : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∃ A B, ScaledSteady sv V W r S s U Z (N s) (M s) (d s) A B ∧
      23*(A+B+Q s) < (dilate (core V) s).fusionPower sv 10 := by
  have pos := (power_margins pv lo hi).1
  filter_upwards [scaled_steady pv pw pr small area lo hi dep tn tm U Z,
    eventually_gt_atTop (0:ℝ),
    tq.eventually (gt_mem_nhds (show 0 < 0.008*(core V).bremsPower 10 by positivity))]
    with s h ps q
  obtain ⟨A,B,steady⟩ := h
  refine ⟨A,B,steady,?_⟩
  obtain ⟨_,_,_,_,_,ab,fp,_⟩ := steady
  rw [(scale_powers (core V) 10 sv ps).2.1] at ab fp
  linarith only [ab,fp,(div_lt_iff₀ (sq_pos_of_pos ps)).mp q, mul_pos pos (sq_pos_of_pos ps)]

end PlasmaLean.Circular.Winding
