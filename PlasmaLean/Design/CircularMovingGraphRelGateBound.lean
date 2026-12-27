/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateBudgetSpace
public import PlasmaLean.Design.CircularMovingGraphRelGateLaw

/-! # A momentum radius independent of the angular step and outer window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse

open RelJump Rel.Transfer
open Kernel.Local.Reaction (Parameters)

variable {q : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < masses i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}


def launchEnergy (x₀ : Total) (u₀ : MaxwellGroup.State) :=
  ‖u₀‖^2/2 + moment (energy masses) 0 x₀

def fieldCap (x₀ : Total) (u₀ : MaxwellGroup.State) :=
  Real.sqrt (2*launchEnergy x₀ u₀)

def acceleration (k : MaxwellGroup.Kernel) (q : Fin 6 → ℝ)
    (x₀ : Total) (u₀ : MaxwellGroup.State) :=
  ‖q‖ * (‖readE‖ * (k.size * fieldCap x₀ u₀))

theorem acceleration_nonneg : 0 ≤ acceleration k q x₀ u₀ := by
  unfold acceleration fieldCap MaxwellGroup.Kernel.size
  positivity

variable (s : Sensors) (b : Calibrated) (B : Parameters)
    {src : Source q T (B.loss+Sensors.shift B) M N P
      (combined B (s.theta b) (s.gain b B))}
    (r : Pulse src h masses pm k p D δ R x₀ u₀ u f)


include r

theorem energy_bound (cap : ∀ t ∈ Icc 0 T, M+t*N ≤ s.v.M) (t : MaxwellGroup.Window T) :
    ‖u t‖ ≤ fieldCap x₀ u₀ := by
  have g : 0 ≤ moment (energy masses) t (f t) := by
    apply integral_nonneg_of_ae
    filter_upwards [r.evolution.box t t.property] with z d
    exact mul_nonneg d.1 (Real.sqrt_nonneg _)
  have j : 0 ≤ ∫ v in (0:ℝ)..t.val, ∫ x, localLoss s b B (atPoint (f v) x) := by
    refine intervalIntegral.integral_nonneg t.property.1 ?_
    intro l hl
    have d := Icc_subset_Icc_right t.property.2 hl
    exact r.controlled_loss s b B d (cap _ d)
  apply Real.le_sqrt_of_sq_le
  unfold launchEnergy
  linarith [r.controlled_balance s b B cap t]

theorem acceleration_bound (cap : ∀ t ∈ Icc 0 T, M+t*N ≤ s.v.M) (l : ℝ) :
    ‖q‖ * ‖observedE k p u l‖ ≤ acceleration k q x₀ u₀ := by
  have c : 0 ≤ k.size := Real.sqrt_nonneg _
  have d : 0 ≤ fieldCap x₀ u₀ := Real.sqrt_nonneg _
  unfold acceleration
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  let t := projIcc 0 T p l
  change ‖readE (k.observe (u t) x)‖ ≤ _
  exact (readE.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((k.observe_bound (u t) x).trans (mul_le_mul_of_nonneg_left
      (r.energy_bound s b B cap t) c)) (norm_nonneg _))

theorem envelope_bound (cap : ∀ t ∈ Icc 0 T, M+t*N ≤ s.v.M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ l in (0:ℝ)..t, ‖q‖ * ‖observedE k p u l‖) ≤ T * acceleration k q x₀ u₀ := by
  refine (intervalIntegral.integral_mono_on ht.1
    ((electricRate_cont q k p u).intervalIntegrable _ _)
    intervalIntegrable_const (fun l _ => r.acceleration_bound s b B cap l)).trans ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht.2 acceleration_nonneg

theorem occupied (cap : ∀ t ∈ Icc 0 T, M+t*N ≤ s.v.M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 (P + T * acceleration k q x₀ u₀) → f t z = 0 := by
  have a := r.envelope_bound s b B cap ht
  filter_upwards [(r.location t ht).2] with z h j
  exact h (fun e => j (closedBall_subset_closedBall (add_le_add_right a _) e))

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
