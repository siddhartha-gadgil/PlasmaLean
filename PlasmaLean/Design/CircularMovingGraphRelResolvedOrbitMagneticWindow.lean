/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticDetector

/-! # A boundary contact activates the scalar detector only in a narrow strip -/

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

theorem variable_eq (m : Mask k) (ℓ : ℝ) (i : Fin 4) (y : SI.System W) (s : Phase) :
    (variableJet m ℓ i y).1 s =
      m.η (ℓ⁻¹ • s.2.1) * k.adjusted (Collar.coupling i * ℓ) (ℓ⁻¹ • s.2.1) s.2.2 := by
  change height m ℓ s.2.1 + ⟪s.2.2,correction m ℓ i s.2.1⟫ = _
  rw [height,correction,Mask.localize,real_inner_smul_right,real_inner_smul_right,Collar.adjusted]
  ring

theorem detector_eq (m : Mask k) (ℓ : ℝ) (i : Fin 4) (y : SI.System W) (s : Phase) :
    (detector m ℓ i y).1 s = ((variableJet m ℓ i y).1 s)^2 +
      (k.δ * (1 - m.η (ℓ⁻¹ • s.2.1)))^2 := by rw [pow_two]; rfl

/-- A single radius for all active momenta in the collar. -/
def Window (k : Collar B) (i : Fin 4) (ℓ P r : ℝ) : Prop :=
  0 < r ∧ P / |Collar.coupling i * ℓ| * k.A ≤ r ∧ 10*r < k.δ

theorem at_contact (m : Mask k) (y : SI.System W) (u : Window k i ℓ P r)
    (a : k.Zero (ℓ⁻¹ • s.2.1)) (p : ‖s.2.2‖ ≤ P) :
    (detector m ℓ i y).1 s ≤ r^2 := by
  have j : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2) :=
    ⟨subset_closure a.1,by rw [a.2,abs_zero]; exact (half_pos k.positive).le⟩
  have w := k.adjustment (Collar.coupling i * ℓ) a.1 p
  rw [a.2,sub_zero] at w
  rw [detector_eq,variable_eq,(m.on _ j).self_of_nhds]
  simp only [one_mul,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  exact sq_le_sq' (abs_le.mp (w.trans u.2.1)).1 (abs_le.mp (w.trans u.2.1)).2

theorem localized (u : Window k i ℓ P r)
    (e : (detector m ℓ i y).1 s ≤ (2*r)^2)
    (p : ℓ⁻¹ • s.2.1 ∈ k.Ω → ‖s.2.2‖ ≤ P) :
    ℓ⁻¹ • s.2.1 ∈ k.strip (3*r) ∧
      |k.adjusted (Collar.coupling i * ℓ) (ℓ⁻¹ • s.2.1) s.2.2| ≤ 2*r := by
  have l := u.1
  rw [detector_eq,variable_eq] at e
  have f := abs_le.mpr (abs_le_of_sq_le_sq'
    ((le_add_of_nonneg_right (sq_nonneg _)).trans e) (by positivity))
  have a := (abs_le_of_sq_le_sq' ((le_add_of_nonneg_left (sq_nonneg _)).trans e)
    (by positivity)).2
  have w : 1/2 < m.η (ℓ⁻¹ • s.2.1) := by
    by_contra! b
    linarith only [mul_le_mul_of_nonneg_left b k.positive.le,a,u.2.2,l]
  have j : ℓ⁻¹ • s.2.1 ∈ k.Ω := by
    by_contra b
    rw [(m.off _ b).self_of_nhds] at w
    norm_num at w
  rw [abs_mul,abs_of_pos (by linarith only [w] : 0 < m.η (ℓ⁻¹ • s.2.1))] at f
  have h := (k.radial_le (Collar.coupling i * ℓ) j (p j)).trans
    (add_le_add le_rfl u.2.1)
  have v : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2) := by
    refine ⟨subset_closure j,?_⟩
    linarith only [f,h,u.2.2,mul_le_mul_of_nonneg_right w.le
      (abs_nonneg (k.adjusted (Collar.coupling i * ℓ) (ℓ⁻¹ • s.2.1) s.2.2))]
  rw [(m.on _ v).self_of_nhds,one_mul] at f
  exact ⟨⟨subset_closure j,by linarith only [h,f]⟩,f⟩

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
