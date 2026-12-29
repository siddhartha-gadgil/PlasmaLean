/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticDerivative

/-! # The magnetic cancellation with angular diffusion and changing Maxwell fields -/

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
namespace Magnetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ : ℝ} {F : Space → Space}
    {h : Space → ℝ} {s : Gross.Tree.Kinetic.State}

variable {m : Mask k} {r P V : ℝ}

/-- Additional electric field and magnetic force per unit velocity charge
relative to the reference field used in the radial correction. -/
def mismatch (B : Space → Space) (ℓ : ℝ) (y : SI.System W) (i : Fin 4) (s : Phase) :=
  y.E s.1 s.2.1 + cross (SI.speed i s.2.2) (y.B s.1 s.2.1 - B (ℓ⁻¹ • s.2.1))

theorem mismatch_zero (a : Aligned k y ℓ) (i : Fin 4)
    (p : ℓ⁻¹ • s.2.1 ∈ k.Ω) : mismatch B ℓ y i s = 0 := by
  obtain ⟨u,v⟩ := a s.1 s.2.1 p
  rw [mismatch,u,v,sub_self,zero_add,← crossBilinear_apply,map_zero]

theorem drift_split (B : Space → Space) (l : 0 < ℓ) (y : SI.System W)
    (i : Fin 4) (s : Phase) : angularDrift y i s =
      (Collar.coupling i * ℓ) • cross (ℓ⁻¹ • SI.speed i s.2.2) (B (ℓ⁻¹ • s.2.1)) +
      Collar.coupling i • mismatch B ℓ y i s - (2 * frequency y i s) • s.2.2 := by
  rw [angularDrift,← Collar.scaled_force l,mismatch,← smul_add,
    ← crossBilinear_apply,← crossBilinear_apply,map_sub]
  change Collar.coupling i • (y.E s.1 s.2.1 + cross (SI.speed i s.2.2) (y.B s.1 s.2.1)) - _ = _
  simp only [crossBilinear_apply]
  congr 2
  abel

theorem correction_eq (m : Mask k) (i : Fin 4) {x : Space}
    (a : ℓ⁻¹ • x ∈ k.strip (k.δ/2)) :
    correction m ℓ i x = (Collar.coupling i * ℓ)⁻¹ • corrector B k.g (ℓ⁻¹ • x) := by
  rw [correction,(m.inside _ a).self_of_nhds]

theorem variable_drift (m : Mask k) (l : 0 < ℓ) (y : SI.System W) (i : Fin 4)
    (a : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2)) :
    (variableJet m ℓ i y).2.1 s =
      k.drift (Collar.coupling i * ℓ) (ℓ⁻¹ • s.2.1) (ℓ⁻¹ • SI.speed i s.2.2) s.2.2 +
      ℓ⁻¹ * ⟪mismatch B ℓ y i s,corrector B k.g (ℓ⁻¹ • s.2.1)⟫ -
      2 * frequency y i s * ⟪s.2.2,correction m ℓ i s.2.1⟫ := by
  have g := k.strip_subset (half_lt_self k.positive) a
  change fderiv ℝ (height m ℓ) s.2.1 (SI.speed i s.2.2) +
    (⟪angularDrift y i s,correction m ℓ i s.2.1⟫ +
      ⟪s.2.2,fderiv ℝ (correction m ℓ i) s.2.1 (SI.speed i s.2.2)⟫) = _
  rw [height_deriv m a,correction_deriv m i a,drift_split B l,
      Collar.drift,← k.cancel g,correction_eq m i a]
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  have c := coupling_ne i
  field_simp
  ring

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
