/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.VacuumBoozerTorus
public import PlasmaLean.Theory.Contract.EmbeddedSurfaces
import Mathlib.Tactic

/-! # Four tangent planes on an orbit of laboratory rotations

The four samples use co-rotating orthonormal components at the same
cylindrical radius and height. Two opposite phase pairs give independent
differences of their angular slopes. No Ampère current is prescribed.
-/
public section
noncomputable section
namespace PlasmaLean.Design.MarkedNormalCrossings
open Fields Fields.VacuumBoozer Contract
open scoped RealInnerProductSpace

/-- Actual field-torus invariance annihilates the gradient of a local defining
function. Straight field angles do not have to agree with graph polar angles. -/
theorem graph_normal {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι θ φ : ℝ}
    (torus : FieldTorus B R z ι) (g : Space → ℝ) (normal : Space →L[ℝ] ℝ)
    (diff : HasFDerivAt g normal (cylTorus R z θ φ))
    (surface : ∀ q s, g (cylTorus R z q s) = 0) :
    normal (B (cylTorus R z θ φ)) = 0 := by
  obtain ⟨c, flow⟩ := torus.flow θ φ
  have clock := inner_toroidal_line (R := R) (z := z) flow (torus.R_pos θ φ)
  have hc : c ≠ 0 := by intro e; simp [e] at clock
  have hd : HasFDerivAt g normal (cylTorus R z (θ + 0 * ι) (φ + 0)) := by simpa using diff
  have path := hd.comp_hasDerivAt 0 flow
  have eq : (g ∘ fun t => cylTorus R z (θ + t * ι) (φ + t)) = fun _ => 0 := by
    funext t; apply surface
  change HasDerivAt (g ∘ fun t => cylTorus R z (θ + t * ι) (φ + t))
    (normal (c • B (cylTorus R z θ φ))) 0 at path
  rw [eq] at path
  have h := path.unique (hasDerivAt_const 0 (0 : ℝ))
  rw [map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc

/-- A trial vector within distance d of a tangent vector has scalar graph
residual at most 2d whenever the graph covector has norm at most two. -/
theorem graph_error (N : Space →L[ℝ] ℝ) (v w : Space) {d : ℝ}
    (lip : ‖N‖ ≤ 2) (tangent : N v = 0) (close : ‖w - v‖ ≤ d) : |N w| ≤ 2 * d := by
  have h := N.le_opNorm (w - v)
  rw [map_sub, tangent, sub_zero, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul lip close (norm_nonneg _) (by norm_num))

/-- The shared radial component cancels when the two sampled planes are
subtracted. Slopes may include an arbitrary common axisymmetric mean. -/
theorem paired_rows {r t s a b c d u v ε err : ℝ}
    (p : |r - a * t - b * s| ≤ err) (m : |r - c * t - d * s| ≤ err)
    (angle : a - c = 2 * ε * u) (axial : b - d = 2 * ε * v) :
    |ε * (u * t + v * s)| ≤ err := by
  have eq : 2 * (ε * (u * t + v * s)) = (r - c * t - d * s) - (r - a * t - b * s) := by
    linear_combination -t * angle - s * axial
  exact abs_le.mpr ⟨by linarith only [eq, (abs_le.mp p).2, (abs_le.mp m).1],
    by linarith only [eq, (abs_le.mp p).1, (abs_le.mp m).2]⟩

/-- Cofactor observability of the toroidal slope from two independent
normal differences. Neither measured tangency error has a prescribed sign. -/
theorem toroidal_error {u v w z t s ε err : ℝ}
    (a : |ε * (u * t + v * s)| ≤ err) (b : |ε * (w * t + z * s)| ≤ err) :
    |u * z - v * w| * |ε * s| ≤ (|u| + |w|) * err := by
  rw [← abs_mul]
  have eq : (u * z - v * w) * (ε * s) =
      u * (ε * (w * t + z * s)) - w * (ε * (u * t + v * s)) := by ring
  rw [eq]
  have tri := abs_sub_le (u * (ε * (w * t + z * s))) 0 (w * (ε * (u * t + v * s)))
  simp only [sub_zero, zero_sub, abs_neg] at tri
  rw [abs_mul u, abs_mul w] at tri
  rw [add_mul]
  exact tri.trans (add_le_add (mul_le_mul_of_nonneg_left b (abs_nonneg u))
    (mul_le_mul_of_nonneg_left a (abs_nonneg w)))

/-- When all four planes annihilate one co-rotating vector its toroidal
component vanishes. Purely radial and poloidal velocities cannot supply
the toroidal clock required by FieldTorus. -/
theorem no_clock {u v w z t s : ℝ} (rank : u * z - v * w ≠ 0)
    (first : u * t + v * s = 0) (second : w * t + z * s = 0) : s = 0 := by
  have h : (u * z - v * w) * s = 0 := by linear_combination u * second - w * first
  exact (mul_eq_zero.mp h).resolve_left rank

/-- Applied to the actual physical toroidal clock at one of the crossing
points this rejects the native C1 object for every proposed winding value. -/
theorem no_marked_field_torus {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι θ φ : ℝ}
    {u v w z₁ t c : ℝ} (rank : u * z₁ - v * w ≠ 0) (scale : c ≠ 0)
    (reading : FieldTorus B R z ι →
      u * t + v * (c * toroidalComp B (cylTorus R z) θ φ) = 0 ∧
      w * t + z₁ * (c * toroidalComp B (cylTorus R z) θ φ) = 0) :
    ¬ FieldTorus B R z ι := by
  intro torus
  have data := reading torus
  exact (torus.toroidalComp_ne_zero θ φ)
    ((mul_eq_zero.mp (no_clock rank data.1 data.2)).resolve_left scale)

/-- A four-sample test directly on the Cartesian field and the marked torus.
At a common radius and height an axisymmetric field gives shared cylindrical
components. The chart readings include the corresponding metric factors. -/
theorem four_graphs_exclude {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (g : Space → ℝ) (θ φ : Fin 4 → ℝ) (N : Fin 4 → Space →L[ℝ] ℝ)
    (A C : Fin 4 → ℝ) (rad pol scale : ℝ) (hs : scale ≠ 0)
    (level : ∀ q s, g (cylTorus R z q s) = 0)
    (diff : ∀ i, HasFDerivAt g (N i) (cylTorus R z (θ i) (φ i)))
    (readout : ∀ i, N i (B (cylTorus R z (θ i) (φ i))) =
      rad - A i * pol - C i * (scale * toroidalComp B (cylTorus R z) (θ 0) (φ 0)))
    (rank : (A 0 - A 1) * (C 2 - C 3) - (C 0 - C 1) * (A 2 - A 3) ≠ 0) :
    ¬ FieldTorus B R z ι := by
  apply no_marked_field_torus (t := pol) (θ := θ 0) (φ := φ 0) rank hs
  intro torus
  have rows (i : Fin 4) := (readout i).symm.trans (graph_normal torus g (N i) (diff i) level)
  constructor
  · linear_combination rows 1 - rows 0
  · linear_combination rows 3 - rows 2

/-- A mandatory original mark in the embedded surface family suffices. -/
theorem no_embedded_mark {B : Space → Space} {μ I ι : ℝ} {family : Set SurfaceData}
    {mark : SurfaceData} (mem : mark ∈ family)
    (fail : ¬ FieldTorus B mark.R mark.z mark.iota) :
    ¬ EmbeddedCurrentFreeTransform μ B family I ι := by
  intro accepted
  exact fail (accepted.torus mark mem).1

/-- The physical metric factor h (within 1%) has been included in the
unscaled toroidal component. Costs apply to the same four spatial samples. -/
theorem mark_prices {det col gauge d ε Bφ h : ℝ}
    (hd : 0 ≤ d) (eps : 0 < ε) (metric : h ≤ 1.01) (clock : |Bφ| ≤ h * gauge)
    (g : 0 ≤ gauge) (readout : det * (ε * gauge) ≤ col * (2 * d)) :
    (600000000 ≤ det → col ≤ 110000 → 2600 * ε * |Bφ| ≤ d) ∧
    (3000000000 ≤ det → col ≤ 240000 → 6100 * ε * |Bφ| ≤ d) := by
  have angle := mul_le_mul_of_nonneg_left (clock.trans (mul_le_mul_of_nonneg_right metric g)) eps.le
  constructor <;> intro low high
  · linarith only [angle, readout, mul_le_mul_of_nonneg_right low (mul_nonneg eps.le g),
      mul_le_mul_of_nonneg_right high (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd),
      mul_nonneg eps.le g]
  · linarith only [angle, readout, mul_le_mul_of_nonneg_right low (mul_nonneg eps.le g),
      mul_le_mul_of_nonneg_right high (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd),
      mul_nonneg eps.le g]

end PlasmaLean.Design.MarkedNormalCrossings
