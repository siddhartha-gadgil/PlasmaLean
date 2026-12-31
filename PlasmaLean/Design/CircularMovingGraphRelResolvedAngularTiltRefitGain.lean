/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitBounds
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationCoefficientHorizons

/-! # Strict clock gain from convexity of the relaxation curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
open Set Filter Topology Metric

variable {η p z y : ℝ} {Φ : ℝ → ℝ}

/-- A strict convexity argument uses a point strictly between the two
thresholds. The launch limit need not have a finite right derivative. -/
theorem chord (c : StrictConvexOn ℝ (Ioi 0) Φ)
    (f : Tendsto Φ (𝓝[>] 0) (𝓝 p)) (i : 0 < z) (j : z < y) :
    y * Φ z < (y-z)*p + z*Φ y := by
  let m := z/2
  have a : 0 < m := half_pos i
  have b : m < z := half_lt_self i
  have k : z*Φ m ≤ (z-m)*p + m*Φ z := by
    have u : Tendsto (fun s => (z-s)*Φ m) (𝓝[>] 0) (𝓝 ((z-0)*Φ m)) :=
      (tendsto_const_nhds.sub (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).mul_const _
    have v : Tendsto (fun s => (z-m)*Φ s + (m-s)*Φ z) (𝓝[>] 0)
        (𝓝 ((z-m)*p + (m-0)*Φ z)) :=
      (f.const_mul _).add ((tendsto_const_nhds.sub (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).mul_const _)
    simp only [sub_zero] at u v
    apply le_of_tendsto_of_tendsto u v
    filter_upwards [Ioo_mem_nhdsGT a] with s hs
    exact c.convexOn.secant_mono_aux1 hs.1 (show z ∈ Ioi (0:ℝ) from i) hs.2 b
  have u := div_pos (sub_pos.mpr j) (sub_pos.mpr (b.trans j))
  have v := div_pos (sub_pos.mpr b) (sub_pos.mpr (b.trans j))
  have eq : (y-z)/(y-m) + (z-m)/(y-m) = 1 := by
    rw [← add_div,show y-z+(z-m) = y-m by ring,div_self (sub_pos.mpr (b.trans j)).ne']
  have q := c.2 a (i.trans j) (b.trans j).ne u v eq
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (y-z)/(y-m)*m + (z-m)/(y-m)*y = z by
      have : y-m ≠ 0 := (sub_pos.mpr (b.trans j)).ne'
      field_simp
      ring,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
      lt_div_iff₀ (sub_pos.mpr (b.trans j))] at q
  apply lt_of_mul_lt_mul_left _ i.le
  unfold m at k q
  linarith only [mul_lt_mul_of_pos_left q i,mul_le_mul_of_nonneg_left k (sub_pos.mpr j).le]

theorem relative_gain (c : StrictConvexOn ℝ (Ioi 0) Φ) (m : StrictAntiOn Φ (Ioi 0))
    (f : Tendsto Φ (𝓝[>] 0) (𝓝 p)) (i : 0 < z) (j : 0 < y)
    (a : 0 < η) (b : η < 1) (h : 0 < p)
    (u : Φ z = (1-η)*p) (v : Φ y = (1-expanded η)*p) :
    2*z < (1+η)*y := by
  have w : z < y := by
    by_contra! t
    have g := m.antitoneOn j i t
    linarith only [g,u,v,mul_lt_mul_of_pos_right (expand_mem a b).1 h]
  have k := chord c f i w
  rw [u,v] at k
  apply lt_of_mul_lt_mul_right _ (mul_pos a h).le
  linarith only [mul_lt_mul_of_pos_left k (by positivity : 0 < 1+η),
    congrArg (fun x => x*z*p) (expand_id a)]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
