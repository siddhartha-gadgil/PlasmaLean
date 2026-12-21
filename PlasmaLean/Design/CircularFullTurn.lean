/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularDirect
public import PlasmaLean.Design.CircularForced

/-! # Cubic change in the full-turn map from a transverse field perturbation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Topology

/-- The cubic coefficient of the change in the full-turn map is obtained
by solving the normalized driven system and converting back to cylindrical
coordinates. The field limit is measured only on the reference ray. -/
theorem full_turn {p q : Poly} (g : Flow p (2*π)) (f : Flow q (2*π))
    (hh : IsHarmonic p) (hp : Seed.Fits p) (ih : IsHarmonic q) (iq : Seed.Fits q)
    (x y : ℝ) {B : ℝ → Euclid3} (cb : ContinuousOn B (Icc (-(2*π)) (2*π)))
    (hb : ∀ t, angular t (B t) = 0)
    (lim : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-(2*π)) (2*π),
      ‖(e^3)⁻¹ • (field q (t,g.ray x y e t) - field p (t,g.ray x y e t)) - B t‖ < δ)
    {X Y : ℝ → ℝ}
    (h : ∀ t, Driven X Y (fun s => radial s (B s) / √(2-cos s))
      (fun s => B s 2 / √(2-cos s)) t) (hx : X 0 = 0) (hy : Y 0 = 0) :
    Tendsto (fun e => (e^3)⁻¹ • (f.ray x y e (2*π) - g.ray x y e (2*π)))
      (𝓝[≠] 0) (𝓝 (physicalDriven X Y (2*π))) := by
  have hj : 0 < (3 : ℕ) := by norm_num
  have force := (g.field_inputs (q := q) hh hp x y hj cb hb lim).1
  have eq (t : ℝ) : physicalDriven (fun s => radial s (B s) / √(2-cos s))
      (fun s => B s 2 / √(2-cos s)) t =
      (radial t (B t)/(2-cos t), B t 2/(2-cos t)) := by
    have hp' : 0 ≤ 2-cos t := by linarith [cos_le_one t]
    simp only [physicalDriven,div_div,Real.mul_self_sqrt hp']
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have diff := g.ray_difference (x := x) (y := y) f hh hp ih iq hj
    (by simpa only [eq] using force) h hx hy δ hd
  filter_upwards [diff] with e he
  rw [dist_eq_norm]
  exact he (2*π) ⟨neg_le_self (by positivity),le_rfl⟩

end PlasmaLean.Circular.Construction.Flow
