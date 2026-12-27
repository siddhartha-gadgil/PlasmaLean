/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointFieldFree

/-! # Charged field representatives of a realized planar interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel


open Flight Flight.Species Kernel.Local.Reaction

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

def normalCurrent := Kinetic.current e L (linePhase r.b r.g)

def chargeE (i : Fin 6) (x : ℝ × ℝ) :=
  charges e i • Line.electric H (normalCurrent r) x

def chargeForce (i : Fin 6) (x : ℝ × ℝ) (p : Space) :=
  charges e i • (Line.electric H (normalCurrent r) x +
    cross (Kinetic.velocity (i,p)) (Line.magnetic H (normalCurrent r) x))

theorem normal_speed (i : Fin 6) (p : Space) : |Kinetic.velocity (i,p) 2| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans (Average.V_bound (masses_pos i) p)

theorem radial_force (i : Fin 6) (x : ℝ × ℝ) (p : Space) :
    ⟪p,chargeForce r i x p⟫ = ⟪p,chargeE r i x⟫ := by
  have smul_cross (q : ℝ) (a b : Space) : cross (q • a) b = q • cross a b := by
    ext i; fin_cases i <;> simp [cross,crossProduct]
  unfold chargeForce chargeE Kinetic.velocity Average.V
  rw [real_inner_smul_right,inner_add_right,smul_cross,real_inner_smul_right,
    inner_cross_left_self,mul_zero,add_zero,real_inner_smul_right]

/-- The chosen smooth electric fields approximate the actual charged forcing
on the whole time slab. No additional Maxwell field representatives are assumed. -/
theorem actual_smoothing (i : Fin 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ F : ℝ × ℝ → Space, ContDiff ℝ ∞ F ∧
        ∀ᵐ x ∂Planar.slab T, ‖chargeE r i x - F x‖ ≤ C * (η + strip η x) ∧
          ‖F x‖ ≤ C ∧ (∀ p, ‖chargeForce r i x p‖ ≤ C) ∧
          ∀ v : ℝ, |v| ≤ 1 → ‖fderiv ℝ F x (1,v)‖ ≤ C * (1 + strip η x / η) := by
  obtain ⟨_,_,hs⟩ := r.step
  obtain ⟨_,lips⟩ := r.solution.lipschitz
  obtain ⟨C,c,j⟩ := FrontApprox.charged hs (charges e i) lips
  let R := D + drivenEnvelope e M P D T par
  let q := charges e i
  have hi : Line.Incident H D := by
    refine ⟨?_,r.bd⟩
    rw [funext hs]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have pr : 0 ≤ R := add_nonneg ((norm_nonneg _).trans (r.bd 0))
    ((norm_nonneg _).trans (r.solution.controlled 0 ⟨le_rfl,r.pt.le⟩ 0))
  have pc : C ≤ 2*(C+‖q‖*R) := by linarith [mul_nonneg (norm_nonneg q) pr]
  refine ⟨_,c.trans pc,fun η pe he => ?_⟩
  obtain ⟨F,cf,hf⟩ := j η pe
  refine ⟨F,cf,?_⟩
  filter_upwards [r.solution.identify,Line.slab_interior T] with x hx ht
  have m := hf x
  have split := Line.split H (normalCurrent r) x
  have hxe : (r.Y x).1 = Line.electric 0 (normalCurrent r) x := congrArg Prod.fst hx
  have hxb : (r.Y x).2 = Line.magnetic 0 (normalCurrent r) x := congrArg Prod.snd hx
  have cc := r.solution.controlled x.1 (Ioo_subset_Icc_self ht) x.2
  have eb : ‖Line.electric H (normalCurrent r) x‖ ≤ R := by
    rw [split.1,← hxe]
    exact (norm_add_le _ _).trans (add_le_add (Kinetic.incident_bound hi x).1
      ((norm_fst_le _).trans cc))
  have mb : ‖Line.magnetic H (normalCurrent r) x‖ ≤ R := by
    rw [split.2,← hxb]
    exact (norm_add_le _ _).trans (add_le_add (Kinetic.incident_bound hi x).2
      ((norm_snd_le _).trans cc))
  have err : ‖chargeE r i x - F x‖ ≤ C * (η + strip η x) := by
    rw [chargeE,split.1,← hxe]
    exact m.1
  have o := strip_nonneg η x
  refine ⟨err.trans (mul_le_mul_of_nonneg_right pc (by positivity)),?_,?_,
    fun v hv => (m.2 v hv).trans (mul_le_mul_of_nonneg_right pc (by positivity))⟩
  · have g : ‖chargeE r i x‖ ≤ ‖q‖ * R := by
      rw [chargeE,norm_smul]
      exact mul_le_mul_of_nonneg_left eb (norm_nonneg _)
    have a := err.trans (mul_le_mul_of_nonneg_left (add_le_add he (strip_le η x)) c)
    linarith [norm_sub_norm_le (F x) (chargeE r i x),norm_sub_rev (F x) (chargeE r i x),
      mul_nonneg (norm_nonneg q) pr]
  intro p
  rw [chargeForce,norm_smul]
  have b : ‖cross (Kinetic.velocity (i,p)) (Line.magnetic H (normalCurrent r) x)‖ ≤ R :=
    (norm_cross_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (Average.V_bound (masses_pos i) p)).trans mb)
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add eb b))
    (norm_nonneg _)).trans ?_
  change ‖q‖ * (R+R) ≤ _
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
