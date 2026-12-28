/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterRelease

/-! # Charged and electromagnetic momentum flux after release -/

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

open Rel.Kernel Rel.Kernel.Local.Reaction Stress
open scoped RealInnerProductSpace ContDiff

private theorem test_bound (i : Fin 6) {X Y : Space} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    {d : ℝ} {p : Species.Momentum} (h : p ∈ allSlots d) :
    ‖place i (stressTest (masses i) X Y) p‖ ≤ |d| := by
  rw [place]
  split
  · have u : ‖p.2‖ ≤ |d| := (mem_closedBall_zero_iff.mp h.2).trans (le_abs_self _)
    have k := (shell_bounds (masses_pos i) p.2).2
    rw [stressTest,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) (by positivity)).trans
      ((mul_le_mul (mul_le_mul hx u (norm_nonneg _) zero_le_one)
        (mul_le_mul hy k (norm_nonneg _) zero_le_one) (by positivity) (by positivity)).trans_eq
          (by ring))
  rw [norm_zero]
  exact abs_nonneg _

/-- Time-slice measurability when the second test direction is spatially varying. -/
theorem stress_test_meas (t : ℝ) {X : Space} (hx : ‖X‖ ≤ 1)
    {Y : Space → Space} (cy : Continuous Y) (hy : ∀ z, ‖Y z‖ ≤ 1) :
    AEStronglyMeasurable (fun z => r.stressSI t X (Y z) z) volume := by
  have h (i : Fin 6) : LabTest (volume : Measure Space)
      (fun z => place i (stressTest (masses i) X (Y z))) := by
    refine ⟨?_,?_,fun d => ⟨|d|,abs_nonneg _,
      ae_of_all _ fun z _ k => test_bound i hx (hy z) k⟩⟩
    · have f : Continuous (fun p : Space × Species.Momentum =>
          stressTest (masses i) X (Y p.1) p.2.2) :=
        (continuous_const.inner continuous_snd.snd).mul
          ((cy.comp continuous_fst).inner
            ((physical_speed_cont (masses_pos i)).comp continuous_snd.snd))
      exact Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
        f.measurable measurable_const
    intro z j
    by_cases k : j = i
    · simpa only [place,k,ite_true] using stressTest_cont (masses_pos i) X (Y z)
    simp only [place,ite_eq_right k]
    exact continuous_const
  have m := r.traces.meas.comp_measurable
    (show Measurable (fun z => (t,Spatial.back z)) by unfold Spatial.back; fun_prop)
  have a (i) := (h i).measured_stop m.aestronglyMeasurable
    (ae_of_all _ fun z => r.traces.support t (Spatial.back z))
  exact (((((a 0).add (a 1)).add (a 3)).add (a 2)).add (a 4)).const_mul _

/-- Momentum-flux sign convention matching `Stress.row`. Use ε for E and
inverse permeability for B. -/
def fieldFlux (k : ℝ) (X Y F : Space) :=
  k * ((2:ℝ)⁻¹ * ‖F‖^2 * ⟪X,Y⟫ - ⟪X,F⟫ * ⟪Y,F⟫)

theorem fieldFlux_zero (k : ℝ) (X Y : Space) : fieldFlux k X Y 0 = 0 := by
  simp [fieldFlux]

theorem fieldFlux_row (μ p : ℝ) (X Y F : Space) :
    p * ⟪X,Y⟫ + fieldFlux μ⁻¹ X Y F = ⟪Y,Stress.row μ p X F⟫ := by
  rw [Stress.row,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    fieldFlux,real_inner_comm Y X]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem fieldFlux_bound (k : ℝ) {X Y F : Space} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    {d : ℝ} (hf : ‖F‖ ≤ d) : ‖fieldFlux k X Y F‖ ≤ ‖k‖ * (2*d^2) := by
  have h (Z : Space) (hz : ‖Z‖ ≤ 1) (G : Space) :
      |⟪Z,G⟫| ≤ ‖G‖ := (abs_real_inner_le_norm Z G).trans
    (mul_le_of_le_one_left (norm_nonneg _) hz)
  rw [fieldFlux,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  have a := (h X hx Y).trans hy
  have b := (h X hx F).trans hf
  have c := (h Y hy F).trans hf
  have p := (norm_nonneg _).trans hf
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ (2:ℝ)⁻¹ * ‖F‖^2 by positivity),
    Real.norm_eq_abs,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (by positivity) a).trans
    ((mul_le_of_le_one_left (by positivity) (by norm_num : (2:ℝ)⁻¹ ≤ 1)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hf 2)))
    ((mul_le_mul b c (abs_nonneg _) p).trans_eq (sq d).symm)

theorem fieldFlux_meas {m : Measure Space} (k : ℝ) (X : Space) {Y F : Space → Space}
    (cy : Continuous Y) (mf : AEStronglyMeasurable F m) :
    AEStronglyMeasurable (fun z => fieldFlux k X (Y z) (F z)) m := by
  have a : AEStronglyMeasurable (fun _ : Space => X) m := aestronglyMeasurable_const
  have y := cy.aestronglyMeasurable (μ := m)
  exact ((((mf.norm.pow 2).const_mul ((2:ℝ)⁻¹)).mul (a.inner y)).sub
    ((a.inner mf).mul (y.inner mf))).const_mul _

/-- Charged momentum flux and both electromagnetic stresses in SI units,
contracted with test directions. This observable excludes free neutrons. -/
def fluxSI (t : ℝ) (X Y z : Space) : ℝ :=
  r.stressSI t X Y z + fieldFlux ε X Y (r.system.E t z) +
    fieldFlux (permeability ε)⁻¹ X Y (r.system.B t z)

def fluxCap (P : Parameters) (N L ε K : ℝ) :=
  |stressCap P N L| + ‖ε‖ * (2*(‖electricUnit ε‖*K)^2) +
    ‖(permeability ε)⁻¹‖ * (2*(‖magneticUnit ε‖*K)^2)

theorem fluxCap_nonneg (P : Parameters) (N L ε K : ℝ) :
    0 ≤ fluxCap P N L ε K := by unfold fluxCap; positivity

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
variable {K₁ : ℝ}
    (d : Observed (Dilation.back (SI.light*Λ) ⁻¹' W) (r.run.run 0).u₀
      (H ∘ Dilation.back Λ) r.run.J K₁)

include wall in
theorem flux_cap (hd : d.Every) {t : ℝ} (ht : t ∈ Icc 0 10)
    {X : Space} (hx : ‖X‖ ≤ 1) {Y : Space → Space} (cy : Continuous Y)
    (hy : ∀ z, ‖Y z‖ ≤ 1) :
    let m := volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W)
    AEStronglyMeasurable (fun z => r.fluxSI t X (Y z) z) m ∧
      ∀ᵐ z ∂m, ‖r.fluxSI t X (Y z) z‖ ≤ fluxCap P N L ε K₁ := by
  intro m
  obtain ⟨me,mb,be,bb⟩ := r.field_caps wall d hd ht
  refine ⟨(((r.stress_test_meas t hx cy hy).restrict).add
    (fieldFlux_meas ε X cy me)).add (fieldFlux_meas _ X cy mb),?_⟩
  filter_upwards [be,bb] with z ez bz
  have a := (r.stress_bound t z hx (hy z)).trans (le_abs_self _)
  have b := fieldFlux_bound ε hx (hy z) ez
  have c := fieldFlux_bound (permeability ε)⁻¹ hx (hy z) bz
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a b)) c)

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
