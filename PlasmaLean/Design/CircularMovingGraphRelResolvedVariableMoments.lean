/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableCharge

/-! # Integrable singular angular weights from the measured momentum drift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

theorem lorentz_meas (y : SI.System W) (i : Fin 4) :
    Measurable (Gross.Tree.Kinetic.lorentz y i) := by
  unfold Gross.Tree.Kinetic.lorentz
  simp only [← y.acceleration]
  exact (y.u i).acceleration.comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

theorem lorentz_int (reg : Cuts.Regular D) (y : SI.System W) (i : Fin 4) :
    Integrable (Gross.Tree.Kinetic.lorentz y i) (occupied D y i 0 10) := by
  have := occupied_finite reg y i 0 10
  exact Integrable.of_bound (lorentz_meas y i).aestronglyMeasurable (y.u i).M
    ((occupied_inside reg y i 0 10).mono fun _ j => lorentz_bound y i _ _ _ j.2.2)

theorem drift_int (reg : Cuts.Regular D) (y : SI.System W) (i : Fin 4) :
    Integrable (angularDrift y i) (occupied D y i 0 10) := by
  refine integrable_piLp_iff.mpr fun j => ?_
  exact (Maximal.regularity reg (momentum_test y i j)).2.2.congr
    (ae_of_all _ (momentum_ito y i j))

/-- The occupation law sees the product of frequency and momentum
norm as integrable, even without a sign or pointwise upper bound on
the frequency. The proof pairs the drift defect with unit momentum. -/
theorem linear_int (reg : Cuts.Regular D) (y : SI.System W) (i : Fin 4) :
    Integrable (fun s => frequency y i s * ‖s.2.2‖) (occupied D y i 0 10) := by
  let f := Gross.Tree.Kinetic.lorentz y i - angularDrift y i
  let g := fun s : Gross.Tree.Kinetic.State => ‖s.2.2‖⁻¹ • s.2.2
  have j : Measurable g := by unfold g; fun_prop
  have b (s) : ‖g s‖ ≤ 1 := by
    rw [show g s = ‖s.2.2‖⁻¹ • s.2.2 from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases z : ‖s.2.2‖ = 0
    · simp [z]
    exact (inv_mul_cancel₀ z).le
  have k : Integrable f (occupied D y i 0 10) := (lorentz_int reg y i).sub (drift_int reg y i)
  have l : Integrable (fun s => ⟪f s,g s⟫) (occupied D y i 0 10) :=
    k.norm.mono' (k.aestronglyMeasurable.inner j.aestronglyMeasurable) (ae_of_all _ fun s =>
      (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (b s)))
  refine (l.div_const 2).congr (ae_of_all _ fun s => ?_)
  simp only [f,g,Pi.sub_apply,angularDrift,sub_sub_cancel,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  by_cases z : ‖s.2.2‖ = 0
  · simp [z]
  field_simp

theorem weighted_int (reg : Cuts.Regular D) (y : SI.System W) (i : Fin 4) (n : ℕ) :
    Integrable (weighted y i n) (occupied D y i 0 10) := by
  cases n with
  | zero =>
    have := occupied_finite reg y i 0 10
    unfold weighted
    simp only [↓reduceIte]
    exact integrable_const _
  | succ n =>
    have c : Continuous (fun s : Gross.Tree.Kinetic.State => ‖s.2.2‖^n) := by fun_prop
    refine (Maximal.bounded_product reg c (linear_int reg y i)).congr (ae_of_all _ fun s => ?_)
    simp [weighted,pow_succ]
    ring

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
