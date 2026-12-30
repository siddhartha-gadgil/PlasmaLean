/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidSensor

/-! # Angular damping cancels transport up to the regularized residual -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

theorem test_drift (m : Mask k) (c : Smooth k) (q : 0 < t)
    (a : y.E s.1 s.2.1 = 0) (i : Fin 4) (ℓ : ℝ) :
    (test m ℓ i t y).2.1 s =
      ⟪SI.speed i s.2.2 - (2*frequency y i s * weight i t s.2.2) • s.2.2,
        vector m ℓ s.2.1⟫ +
      weight i t s.2.2 * (⟪lorentz y i s,vector m ℓ s.2.1⟫ +
        ⟪s.2.2,fderiv ℝ (vector m ℓ) s.2.1 (SI.speed i s.2.2)⟫) := by
  simp [test,Jet.product,scalar,moment,radial_value,radial_drift i q a,Jet.bracket,
    radial_rot,gradient_pair m c,angularDrift,inner_sub_left,real_inner_smul_left]
  ring

theorem rotation_cap (b : Bounds m C) (a : Aligned k y ℓ) (i : Fin 4)
    (j : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2)) :
    ‖lorentz y i s‖ ≤ |Collar.coupling i| * (SI.light * C) := by
  obtain ⟨h,z⟩ := a _ _ (k.strip_subset (half_lt_self k.positive) j)
  change ‖Collar.coupling i • (y.E s.1 s.2.1 +
    cross (SI.speed i s.2.2) (y.B s.1 s.2.1))‖ ≤ _
  rw [h,zero_add,z,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_cross_le _ _).trans
    (mul_le_mul (speed_cap i _) (b.field _ j) (norm_nonneg _) light_pos.le)) (abs_nonneg _)

theorem inner_stream (b : Bounds m C) (c : Smooth k) (a : Aligned k y ℓ)
    (i : Fin 4) (l : 1 ≤ ℓ) (j : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2)) (p : ‖s.2.2‖ ≤ P) :
    |⟪lorentz y i s,vector m ℓ s.2.1⟫ +
      ⟪s.2.2,fderiv ℝ (vector m ℓ) s.2.1 (SI.speed i s.2.2)⟫| ≤
        (|Collar.coupling i| * (SI.light*C) * C + P * (C*SI.light)) / ℓ := by
  have g := k.strip_subset (half_lt_self k.positive) j
  have q : 0 < ℓ := one_pos.trans_le l
  have := b.positive
  have := light_pos
  have e := (abs_real_inner_le_norm _ _).trans (mul_le_mul (rotation_cap b a i j)
    (b.vector_cap q g) (norm_nonneg _) (by positivity))
  have d := (div_le_div_of_nonneg_left (mul_pos b.positive light_pos).le q
    (by nlinarith : ℓ ≤ ℓ^2))
  have w := (abs_real_inner_le_norm _ _).trans (mul_le_mul p
    ((b.transport c q g i s.2.2).trans d) (norm_nonneg _) ((norm_nonneg _).trans p))
  exact ((abs_add_le _ _).trans (add_le_add e w)).trans_eq (by ring)

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
