/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKineticTerminal

/-! # Product tests for local three-dimensional kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T e L b : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × Space → Space} {u₀ : Space → Cell} {g : Fin 6 → Spacetime → Space → ℝ}
    {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}
variable {s : Rel.Transfer.Sensors}

def movingPart (f : Species.Momentum → ℝ) (u : Cell) (D : DerivSpace) :=
  integralTest f u * D (1,0) +
  integralTest (fun y => D (0,Kinetic.velocity y) * f y) u

theorem moving_linear (j : Kinetic.Probe f) {u : Cell} (h : StoppedCell P s L u)
    (D J : DerivSpace) :
    movingPart f u D - movingPart f u J = movingPart f u (D-J) := by
  have a (d : DerivSpace) (i : Fin 6) :
      Continuous (fun x : Space => d (0,Kinetic.velocity (i,x)) * f (i,x)) :=
    (d.continuous.comp (continuous_const.prodMk (Kinetic.velocity_cont.comp
      (continuous_const.prodMk continuous_id)))).mul (j i).1.continuous
  unfold movingPart
  rw [add_sub_add_comm,← mul_sub]
  congr 1
  unfold integralTest
  erw [← integral_sub (h.integrable (a D)) (h.integrable (a J))]
  simp only [show ∀ x, (D-J) x = D x - J x from fun _ => rfl,sub_mul,mul_sub]

theorem moving_bounded (j : Kinetic.Probe f) (P : Parameters) (s : Rel.Transfer.Sensors)
    (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, StoppedCell P s L u → ∀ D : DerivSpace,
      ‖movingPart f u D‖ ≤ C * ‖D‖ := by
  have fc : Continuous f := continuous_prod_of_discrete_left.mpr fun i => (j i).1.continuous
  have cp : IsCompact (allSlots L) := isCompact_univ.prod (isCompact_closedBall ..)
  obtain ⟨A,a⟩ := cp.exists_bound_of_continuousOn fc.continuousOn
  obtain ⟨B,b⟩ := cp.exists_bound_of_continuousOn Kinetic.velocity_cont.continuousOn
  have mp := s.v.mp
  have m0 : 0 ≤ Species.μ.real (allSlots L) := measureReal_nonneg
  refine ⟨Species.μ.real (allSlots L) * (s.v.M * |A|) +
    Species.μ.real (allSlots L) * (s.v.M * (|B| * |A|)),by positivity,?_⟩
  intro u h D
  unfold movingPart
  rw [add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [norm_mul]
    apply mul_le_mul (integralTest_bound h.box h.support (fun y hy =>
      (a y hy).trans (le_abs_self _))) _ (norm_nonneg _) (by positivity)
    exact (D.le_opNorm _).trans (by simp [Prod.norm_def])
  have e := integralTest_bound (φ:=fun y => D (0,Kinetic.velocity y) * f y)
    (C:=‖D‖ * |B| * |A|) h.box h.support
  refine (e ?_).trans_eq (by ring)
  intro y hy
  rw [norm_mul]
  apply mul_le_mul _ ((a y hy).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
  refine (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Prod.norm_def,norm_zero]
  exact max_le (abs_nonneg _) ((b y hy).trans (le_abs_self _))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
