/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceSplit

/-! # Pricing the extra drift of the rapid detector -/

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

def steady (m : Mask k) (ℓ : ℝ) (i : Fin 4) (t : ℝ) (s : Phase) :=
  ⟪SI.speed i s.2.2 - (2*(t/‖s.2.2‖^3) * weight i t s.2.2) • s.2.2,
    vector m ℓ s.2.1⟫ +
    weight i t s.2.2 * (⟪referenceTurn B ℓ i s,vector m ℓ s.2.1⟫ +
      ⟪s.2.2,fderiv ℝ (vector m ℓ) s.2.1 (SI.speed i s.2.2)⟫)

def excess (m : Mask k) (ℓ : ℝ) (y : SI.System W) (i : Fin 4) (t : ℝ) (s : Phase) :=
  weight i t s.2.2 * ⟪remainder B ℓ y i s,vector m ℓ s.2.1⟫ +
    fderiv ℝ (weight i t) s.2.2 (remainder B ℓ y i s) *
      ⟪s.2.2,vector m ℓ s.2.1⟫

theorem split (m : Mask k) (c : C2 k) (q : 0 < t)
    (e : frequency y i s = t / ‖s.2.2‖^3) (ℓ : ℝ) :
    (test m ℓ i t y).2.1 s = steady m ℓ i t s + excess m ℓ y i t s := by
  simp [test,Jet.product,scalar,moment,Jet.bracket,radial_value,radial_rate B ℓ y i s q,
    radial_rot,gradient_rule m c,angularDrift,inner_sub_left,real_inner_smul_left,
    force_split B ℓ y i s,inner_add_left,steady,excess,e]
  ring

theorem excess_jet (i : Fin 4) (q : 0 < t) (p v g : Space) :
    |weight i t p * ⟪v,g⟫ + fderiv ℝ (weight i t) p v * ⟪p,g⟫| ≤
      3 * SI.light * ‖p‖^2 * ‖v‖ * ‖g‖ / t := by
  have := light_pos
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (weight_nonneg i q _)]
  exact (add_le_add
    (mul_le_mul (weight_le i q _) (abs_real_inner_le_norm _ _) (abs_nonneg _)
      (by positivity))
    (mul_le_mul (derivative_bound i q _ _) (abs_real_inner_le_norm _ _) (abs_nonneg _)
      (by positivity))).trans_eq (by ring)

def forcePrice (C P : ℝ) (i : Fin 4) := 3 * SI.light * P^2 * |Collar.coupling i| * C

theorem excess_bound {C : ℝ} {m : Mask k} (b : Bounds m C) (u : Band k i C P ℓ t r)
    (v : ℓ⁻¹ • s.2.1 ∈ k.Ω) (p : ‖s.2.2‖ ≤ P) (y : SI.System W) :
    |excess m ℓ y i t s| ≤ forcePrice C P i / (t*ℓ) * ‖mismatch B ℓ y i s‖ := by
  have q : 0 < t := one_pos.trans_le u.rate
  have l : 0 < ℓ := one_pos.trans_le u.length
  have := light_pos
  have := b.positive
  apply (excess_jet i q _ _ _).trans
  rw [remainder,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ 3 * SI.light * P^2 * (|Collar.coupling i| * ‖mismatch B ℓ y i s‖) * (C / ℓ) / t := by
      gcongr
      exact b.vector_cap l v
    _ = _ := by unfold forcePrice; ring

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
