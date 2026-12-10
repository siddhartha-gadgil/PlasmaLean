/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Ballistic flight in a toroidal tube

The short-flight constants use the enclosing minor radius as length unit.
The chord bound for all directions is homogeneous in arbitrary length units.
-/

public section
namespace PlasmaLean.Design.ShapedWallNeutronFlight

/-- The radial error relative to the plane at launch, for any tangential displacement. -/
theorem radial_offset {q v e : ℝ} (hq : 0 < q) (he : 0 ≤ e)
    (hv : v ^ 2 ≤ 2 * q * e) :
    0 ≤ Real.sqrt (q ^ 2 + v ^ 2) - q ∧ Real.sqrt (q ^ 2 + v ^ 2) - q ≤ e := by
  let r := Real.sqrt (q ^ 2 + v ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r ^ 2 = q ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  change 0 ≤ r - q ∧ r - q ≤ e
  constructor
  · by_contra! h
    have hp := mul_pos (show 0 < q - r by linarith) (show 0 < q + r by linarith)
    nlinarith [sq_nonneg v]
  · by_contra! h
    have hp := mul_pos (show 0 < r - (q + e) by linarith)
      (show 0 < r + (q + e) by linarith)
    nlinarith [sq_nonneg e]

/-- Along a 6.5-minor-radius flight the radial error is at most 1/80, even inward. -/
theorem radial_offset_95 {r u v : ℝ} (hr : 2047 ≤ r) (hu : -1 ≤ u) (hv : v ^ 2 ≤ 1) :
    let q := r + (13 / 2 : ℝ) * u
    0 ≤ Real.sqrt (q ^ 2 + ((13 / 2 : ℝ) * v) ^ 2) - q ∧
      Real.sqrt (q ^ 2 + ((13 / 2 : ℝ) * v) ^ 2) - q ≤ 1 / 80 := by
  dsimp
  apply radial_offset (by linarith) (by norm_num)
  nlinarith only [hr, hu, hv]

/-- A 15-minor-radius flight gives a second choice for a larger angular belt. -/
theorem radial_offset_99 {r u v : ℝ} (hr : 2047 ≤ r) (hu : -1 ≤ u) (hv : v ^ 2 ≤ 1) :
    let q := r + 15 * u
    0 ≤ Real.sqrt (q ^ 2 + (15 * v) ^ 2) - q ∧
      Real.sqrt (q ^ 2 + (15 * v) ^ 2) - q ≤ 3 / 50 := by
  dsimp
  apply radial_offset (by linarith) (by norm_num)
  nlinarith only [hr, hu, hv]

/-- A lower bound on the transverse component of a unit direction in an angular belt. -/
theorem transverse_bound {v b vMax bMin : ℝ} (hb : 0 ≤ b) (hm : 0 < bMin)
    (hunit : b ^ 2 + v ^ 2 = 1) (hbelt : v ^ 2 ≤ vMax ^ 2)
    (hmargin : bMin ^ 2 + vMax ^ 2 ≤ 1) : bMin ≤ b := by
  by_contra! h
  have hp := mul_pos (show 0 < bMin - b by linarith) (show 0 < bMin + b by linarith)
  nlinarith

/-- Two points inside a section tube cannot accommodate this planar displacement plus error. -/
theorem endpoint_outside {E : Type*} [NormedAddCommGroup E] (start travel err : E)
    {radius error : ℝ} (hstart : ‖start‖ ≤ radius) (herr : ‖err‖ ≤ error)
    (htravel : 2 * radius + error < ‖travel‖) :
    radius < ‖start + travel + err‖ := by
  have hid : travel = (start + travel + err) - start - err := by abel
  have hb : ‖travel‖ ≤ ‖start + travel + err‖ + ‖start‖ + ‖err‖ := by
    calc
      ‖travel‖ = ‖(start + travel + err) - start - err‖ := congrArg norm hid
      _ ≤ ‖(start + travel + err) - start‖ + ‖err‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_left (norm_sub_le _ _) _
  linarith

/-- The short-flight length, angular threshold and curvature margin leave strict clearance. -/
theorem belt95_margin :
    (31 / 100 : ℝ) ^ 2 + (19 / 20 : ℝ) ^ 2 ≤ 1 ∧
    2 + (1 / 80 : ℝ) < (13 / 2 : ℝ) * (31 / 100 : ℝ) := by norm_num

/-- Corresponding short-flight constants for 99 percent of isotropic directions. -/
theorem belt99_margin :
    (7 / 50 : ℝ) ^ 2 + (99 / 100 : ℝ) ^ 2 ≤ 1 ∧
    2 + (3 / 50 : ℝ) < 15 * (7 / 50 : ℝ) := by norm_num

/-- With normalized minor radius one, any ray in the 95 percent belt has an endpoint
outside the tube at distance 13/2. The error vector is the radial flattening error. -/
theorem endpoint_outside_95 {E : Type*} [NormedAddCommGroup E] (start travel err : E)
    {r u v b : ℝ} (hr : 2047 ≤ r) (hu : -1 ≤ u) (hb : 0 ≤ b)
    (hunit : b ^ 2 + v ^ 2 = 1) (hbelt : v ^ 2 ≤ (19 / 20 : ℝ) ^ 2)
    (hstart : ‖start‖ ≤ 1) (htravel : ‖travel‖ = (13 / 2 : ℝ) * b)
    (herr : ‖err‖ ≤ Real.sqrt ((r + 13 / 2 * u) ^ 2 + (13 / 2 * v) ^ 2) -
      (r + 13 / 2 * u)) : 1 < ‖start + travel + err‖ := by
  have hrad := radial_offset_95 hr hu (show v ^ 2 ≤ 1 by nlinarith only [hbelt])
  have hperp := transverse_bound hb (by norm_num : 0 < (31 / 100 : ℝ))
    hunit hbelt belt95_margin.1
  apply endpoint_outside start travel err hstart (herr.trans hrad.2)
  rw [htravel]
  linarith only [hperp, belt95_margin.2]

/-- Slow particles carrying at most 1/40 of total energy leave a 96.525 percent
energy floor in the fast 99 percent angular belt. -/
theorem fast_belt_energy {total slow collected : ℝ} (hs : slow ≤ total / 40)
    (hc : 99 / 100 * (total - slow) ≤ collected) : 3861 / 4000 * total ≤ collected := by
  linarith

/-- If both endpoints and midpoint of a straight ray remain in the enclosing tube,
its length has a finite bound even for the equatorial tangent directions. -/
theorem chord_bound_all_directions {x₀ y₀ x₁ y₁ dz R a : ℝ}
    (hstart : x₀ ^ 2 + y₀ ^ 2 ≤ (R + a) ^ 2)
    (hfinish : x₁ ^ 2 + y₁ ^ 2 ≤ (R + a) ^ 2)
    (hmid : (R - a) ^ 2 ≤ ((x₀ + x₁) / 2) ^ 2 + ((y₀ + y₁) / 2) ^ 2)
    (hvertical : dz ^ 2 ≤ 4 * a ^ 2) :
    (x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2 + dz ^ 2 ≤ 16 * R * a + 4 * a ^ 2 := by
  nlinarith only [hstart, hfinish, hmid, hvertical]

/-- On a 99% angular belt, at most 0.01 parasitic optical depth and at
least log(50) useful blanket optical depth suffice for the 95% recovery
input of the cycle ledger. All depths refer to the accepted tracks. -/
theorem sufficient_capture {parasitic useful : ℝ} (hp : parasitic ≤ 0.01)
    (hu : Real.log 50 ≤ useful) :
    0.95 < 0.99 * Real.exp (-parasitic) * (1 - Real.exp (-useful)) := by
  have hl := Real.add_one_le_exp (-parasitic)
  have h1 : 0.99 ≤ Real.exp (-parasitic) := by linarith only [hl, hp]
  have he := Real.exp_le_exp.mpr (neg_le_neg hu)
  rw [Real.exp_neg (Real.log 50), Real.exp_log (by norm_num)] at he
  have h2 : 0.98 ≤ 1 - Real.exp (-useful) := by linarith only [he]
  have h : (0.99 : ℝ) * 0.99 * 0.98 ≤
      0.99 * Real.exp (-parasitic) * (1 - Real.exp (-useful)) := by gcongr
  linarith only [h]

end PlasmaLean.Design.ShapedWallNeutronFlight
