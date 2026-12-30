/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSignal

/-! # Scattering length and size cancel in the generator bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal


variable {B : Space → Space} {k : Collar B} {m : Mask k} {r : Patch k U}
    {ℓ V t a M L : ℝ} {s : Phase}

open Rapid

theorem single (l : 0 < ℓ) (q : 1 ≤ t)
    (v : |a| ≤ M/(t*ℓ)) (z : ℝ) :
    |ℓ * Real.sqrt t * Real.cos z * a| ≤ M := by
  have p := one_pos.trans_le q
  have e : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨p.le,by nlinarith⟩
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ℓ * Real.sqrt t)]
  have r : ℓ * Real.sqrt t * |Real.cos z| ≤ t*ℓ :=
    (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      ((mul_le_mul_of_nonneg_left e l.le).trans_eq (mul_comm _ _))
  exact (mul_le_mul r v (abs_nonneg _) (by positivity)).trans_eq
    (mul_div_cancel₀ M (by positivity))

theorem double (l : 0 < ℓ) (q : 0 < t) (b : 0 ≤ M)
    (v : |a| ≤ M/(t*ℓ)) (j : |L| ≤ C/ℓ) (z : ℝ) :
    |(ℓ * Real.sqrt t)^2 * Real.sin z * a * L| ≤ M*C := by
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),mul_pow,Real.sq_sqrt q.le]
  have r := mul_le_of_le_one_right (by positivity : 0 ≤ ℓ^2*t) (Real.abs_sin_le_one z)
  refine (mul_le_mul (mul_le_mul r v (abs_nonneg _) (by positivity)) j
    (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

theorem wave_bound (c : ContDiff ℝ ∞ h) (l : 0 < ℓ) (q : 1 ≤ t)
    (b : 0 ≤ M)
    (m : |u.1 s - h s.2.1| ≤ M / (t*ℓ)) (n : |u.2.1 s| ≤ C / (t*ℓ))
    (e : |fderiv ℝ h s.2.1 (SI.speed i s.2.2)| ≤ L / ℓ) :
    |(wave y i h (ℓ*Real.sqrt t) u).1 s| ≤ 1 + M ∧
    |(wave y i h (ℓ*Real.sqrt t) u).2.1 s| ≤ C + M*L := by
  rw [wave_value,wave_action c]
  exact ⟨(abs_add_le _ _).trans
      (add_le_add (Real.abs_sin_le_one _) (single l q m _)),
    (abs_sub _ _).trans (add_le_add (single l q n _)
      (double l (one_pos.trans_le q) b m e _))⟩

theorem protected_value (b : Rapid.Bounds m C) (c : Smooth k) (f : Aligned k y ℓ)
    (l : 1 ≤ ℓ) (j : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2)) (p : ‖s.2.2‖ ≤ V)
    {α : ℝ} (e : frequency y i s = α / ‖s.2.2‖^3) (w : t = max 1 α) (z : 0 ≤ α) :
    let u := wave y i (height m ℓ) (ℓ * Real.sqrt t) (Rapid.test m ℓ i t y)
    |u.1 s| ≤ 1 + Rapid.displacement C V ∧
    |u.2.1 s| ≤ movePrice C V i + Rapid.displacement C V * (SI.light*C) := by
  have n := one_pos.trans_le l
  have q : 1 ≤ t := (le_max_left _ _).trans_eq w.symm
  have g := k.strip_subset (half_lt_self k.positive) j
  have h := travel_estimate (y:=y) (i:=i) b n (one_pos.trans_le q) g p
  have := light_pos
  have := b.positive
  have := (norm_nonneg _).trans p
  refine wave_bound (smooth_height _ c ℓ) n q (by unfold Rapid.displacement; positivity)
    h (moving_estimate b c f l j p e w z) ?_
  rw [gradient_pair m c]
  exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul (speed_cap _ _)
    (b.vector_cap n g) (norm_nonneg _) light_pos.le)).trans_eq (by ring)

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
