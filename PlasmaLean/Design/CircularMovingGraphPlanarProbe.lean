/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarRaw
public import PlasmaLean.Design.CircularMovingGraphAngleTest

/-! # Smooth radial tests for the one-dimensional kinetic equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open scoped ENNReal
open Transfer
namespace Kinetic

/-- Smooth compact tests are independent for each of the six species. -/
def Probe (f : Species.Momentum → ℝ) : Prop :=
  ∀ i, ContDiff ℝ ∞ (fun x => f (i,x)) ∧ HasCompactSupport (fun x => f (i,x))

/-- Momentum part of the kinetic generator, including rotation diffusion. -/
def action (e : ℝ) (E B : Space) (ν : Fin 6 → Space → ℝ)
    (f : Species.Momentum → ℝ) (y : Species.Momentum) :=
  fderiv ℝ (fun x => f (y.1,x)) y.2 (charges e y.1 • (E + cross (velocity y) B)) +
    ν y.1 y.2 * Bath.AngleTest.lap (fun x => f (y.1,x)) y.2

def truncate (R : ℝ) (f : Species.Momentum → ℝ) (y : Species.Momentum) :=
  Window.outerGate (R+1) y.2 * f y

variable {R : ℝ} {f : Species.Momentum → ℝ} {y : Species.Momentum}

theorem truncate_probe (R : ℝ) (c : ∀ i, ContDiff ℝ ∞ (fun x => f (i,x))) :
    Probe (truncate R f) := by
  intro i
  refine ⟨(Window.outerGate_smooth (R+1)).mul (c i),?_⟩
  let w := Window.outer 0 le_rfl (R+1)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) w.W) ?_
  intro x hx
  by_contra h
  apply hx
  change w.χ x * _ = 0
  rw [w.cut x h,zero_mul]

theorem truncate_eq (f : Species.Momentum → ℝ) (a : y.2 ∈ closedBall (0:Space) R) :
    truncate R f y = f y := by
  have b := Window.outer_plateau 0 le_rfl (R+1) y.2
    ((mem_closedBall_zero_iff.mp a).trans (lt_add_one _).le)
  exact (congrArg (fun s => s*f y) b).trans (one_mul _)

theorem truncate_deriv (f : Species.Momentum → ℝ) (a : y.2 ∈ closedBall (0:Space) R) :
    fderiv ℝ (fun x => truncate R f (y.1,x)) y.2 =
      fderiv ℝ (fun x => f (y.1,x)) y.2 := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (lt_add_one R) a)] with x h
  have b := Window.outer_plateau 0 le_rfl (R+1) x (mem_ball_zero_iff.mp h).le
  exact (congrArg (fun s => s*f (y.1,x)) b).trans (one_mul _)

/-- Along every angular orbit a radial probe is literally constant. Thus
even singular angular rates drop out pointwise in the radial tests. -/
theorem truncate_lap (R : ℝ) (d : ∀ i x p, ‖x‖ = ‖p‖ → f (i,x) = f (i,p))
    (y : Species.Momentum) : Bath.AngleTest.lap (fun x => truncate R f (y.1,x)) y.2 = 0 := by
  unfold Bath.AngleTest.lap
  apply Finset.sum_eq_zero
  intro i _
  have h : Bath.AngleTest.curve (fun x => truncate R f (y.1,x)) i y.2 =
      fun _ => truncate R f y := by
    ext t
    have h : ‖Bath.AngleTest.orbit i y.2 t‖ = ‖y.2‖ := by
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Bath.turn_norm_sq t (i,true) y.2)
    simp only [Bath.AngleTest.curve,Function.comp_apply,truncate,d _ _ _ h,Window.outerGate,h]
  simp [h]

theorem cost_deriv {m : ℝ} (hm : 0 < m) (p v : Space) :
    fderiv ℝ (shellK m) p v = ⟪V m p,v⟫ := by
  have d := (((hasFDerivAt_id (𝕜 := ℝ) p).norm_sq).const_add (m^2)).sqrt (by positivity)
  unfold shellK
  erw [(d.sub_const m).fderiv]
  simp [Average.V,real_inner_smul_left,Collision.H]
  ring

def chargeTest (e : ℝ) (y : Species.Momentum) := charges e y.1

theorem charge_probe (R e : ℝ) : Probe (truncate R (chargeTest e)) :=
  truncate_probe R fun _ => contDiff_const

theorem weight_probe (R : ℝ) : Probe (truncate R weight) := by
  apply truncate_probe
  intro i
  by_cases h : i = 5
  · simp only [weight,ite_eq_left h]
    exact contDiff_const
  simp only [weight,ite_eq_right h]
  exact contDiff_const.add (shellK_smooth (masses_pos i))

variable (e : ℝ) (E B : Space) (ν : Fin 6 → Space → ℝ)

theorem charge_action (a : y.2 ∈ closedBall (0:Space) R) :
    action e E B ν (truncate R (chargeTest e)) y = 0 := by
  rw [action,truncate_deriv _ a,truncate_lap R (f:=chargeTest e) (fun _ _ _ _ => rfl)]
  simp [chargeTest]

theorem weight_action (a : y.2 ∈ closedBall (0:Space) R) :
    action e E B ν (truncate R weight) y = charges e y.1 * ⟪E,velocity y⟫ := by
  have d (i : Fin 6) (x p : Space) (h : ‖x‖ = ‖p‖) : weight (i,x) = weight (i,p) := by
    simp [weight,cost,shellK,h]
  rw [action,truncate_deriv _ a,truncate_lap R d,mul_zero,add_zero]
  by_cases h : y.1 = 5
  · simp [weight,h,charges]
  simp only [weight,ite_eq_right h,cost]
  rw [fderiv_const_add,cost_deriv (masses_pos _)]
  change ⟪velocity y, charges e y.1 • (E + cross (velocity y) B)⟫ = _
  rw [real_inner_smul_right,inner_add_right,inner_cross_left_self,add_zero,real_inner_comm]

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
