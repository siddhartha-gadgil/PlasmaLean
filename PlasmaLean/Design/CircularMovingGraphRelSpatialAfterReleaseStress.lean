/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleasePressure

/-! # Uniform control of the charged pressure tensor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

open Rel.Kernel Rel.Kernel.Local.Reaction
open scoped RealInnerProductSpace

private theorem component_meas (t : ℝ) (i : Fin 6) (X Y : Space) :
    AEStronglyMeasurable (fun z => component i (r.cells t (Spatial.back z)) X Y) volume := by
  have h : LabTest (volume : Measure Space) (fun _ => place i (stressTest (masses i) X Y)) := by
    apply LabTest.fixed
    intro j
    by_cases k : j = i
    · simpa only [place,k,ite_true] using stressTest_cont (masses_pos i) X Y
    simp only [place,ite_eq_right k]
    exact continuous_const
  have m := r.traces.meas.comp_measurable
    (show Measurable (fun z => (t,Spatial.back z)) by unfold Spatial.back; fun_prop)
  exact h.measured_stop m.aestronglyMeasurable
    (ae_of_all _ fun z => r.traces.support t (Spatial.back z))

theorem stress_meas (t : ℝ) (X Y : Space) : AEStronglyMeasurable (r.stressSI t X Y) volume := by
  have h (i) := r.component_meas t i X Y
  exact (((((h 0).add (h 1)).add (h 3)).add (h 2)).add (h 4)).const_mul _

private theorem component_bound (t : ℝ) (z : Space) (i : Fin 6) {X Y : Space}
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖component i (r.cells t z) X Y‖ ≤ Species.μ.real (allSlots L) * ((P.A+10*N)*|L|) := by
  apply integralTest_bound (r.traces.box _ _) (r.traces.support _ _)
  intro y h
  rw [place]
  split
  · have u : ‖y.2‖ ≤ |L| := (mem_closedBall_zero_iff.mp h.2).trans (le_abs_self _)
    have d := (shell_bounds (masses_pos i) y.2).2
    rw [stressTest,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) (by positivity)).trans
      ((mul_le_mul (mul_le_mul hx u (norm_nonneg _) zero_le_one)
        (mul_le_mul hy d (norm_nonneg _) zero_le_one) (by positivity) (by positivity)).trans_eq
          (by ring))
  rw [norm_zero]
  exact abs_nonneg _

/-- A common directional bound independent of the time, sample, sensor, field
cap and dilation. -/
def stressCap (P : Parameters) (N L : ℝ) :=
  ‖pressureUnit‖ * (5 * (Species.μ.real (allSlots L) * ((P.A+10*N)*|L|)))

theorem stress_bound (t : ℝ) (z : Space) {X Y : Space} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖r.stressSI t X Y z‖ ≤ stressCap P N L := by
  rw [stressSI,charged,norm_mul,stressCap]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have g (i) := r.component_bound t (Spatial.back z) i hx hy
  have a := (norm_add_le _ _).trans (add_le_add (g 0) (g 1))
  have b := (norm_add_le _ _).trans (add_le_add a (g 3))
  have d := (norm_add_le _ _).trans (add_le_add b (g 2))
  exact (norm_add_le _ _).trans ((add_le_add d (g 4)).trans_eq (by ring))

/-- The same constant works for every pair of unit test vectors. The reference
is the actual pressure instantaneously before sheet release. The spatial
integral may be taken over all space, including escaped material. -/
def PressureBound (K : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 10, ∀ X Y : Space, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
    SquareBound univ (SI.light*Λ) K (r.stressSI t X Y - r.stressSI 0 X Y)

theorem pressure_bound {B bad : Set Space} {M : ℝ} (pl : 0 < Λ)
    (w : Tube (core v.R v.z) (core v.S v.w) B (SI.light*23) M (SI.light*Λ) bad) :
    r.PressureBound ((2 * stressCap P N L)^2 * M) := by
  intro t ht X Y hx hy
  apply square_bound (mul_pos light_pos pl) w
  · rw [Measure.restrict_univ]
    exact (r.stress_meas t X Y).sub (r.stress_meas 0 X Y)
  · apply ae_of_all
    intro z
    rw [Pi.sub_apply,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (r.stress_bound t z hx hy) (r.stress_bound 0 z hx hy))
  rw [Measure.restrict_univ]
  filter_upwards [r.stress_off_collar ht,r.stress_initial] with z h f k
  have b : z ∉ collar v (SI.light*Λ) (SI.light*13) :=
    fun a => k (collar_subset w (by norm_num : (13:ℝ) ≤ 23) a)
  exact sub_eq_zero.mpr ((h b X Y).trans (f X Y).symm)

theorem uniform_pressure (v : TraceVacuum l j A₀ B₀ D₀ E₀)
    (P : Parameters) (N L : ℝ) {B : Set Space}
    (reg : Regular B) (ba : closure B ⊆ core v.R v.z) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {a : Rel.Kernel.Preparation} {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
        {ε P₀ R Q C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ} {W : Set Space}
        (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol), r.PressureBound Z := by
  obtain ⟨M,pm,good⟩ := common_collar v reg ba
  refine ⟨(2 * stressCap P N L)^2 * M,by positivity,?_⟩
  filter_upwards [good,eventually_gt_atTop 0] with Λ t p a c x y ε P₀ R Q C tol s rate W r
  obtain ⟨bad,w⟩ := t
  exact r.pressure_bound p w

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
