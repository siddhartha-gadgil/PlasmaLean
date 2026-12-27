/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasFloorCompare

/-! # A sufficient velocity-ball tolerance for the angular density and temperature floors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

open Metric
variable {F c R b β U D δ T m ε : ℝ} {f : Space → ℝ}

theorem maxwell_slice (p : 0 < β) (pb : 0 < b) :
    AngularSlice (b/gasZ β) (fun v => b*gasMax β v) := by
  refine ⟨(gasMax_int p).const_mul b,?_,ae_of_all _ fun v => ?_⟩
  · simp_rw [mul_left_comm _ b (gasMax β _)]
    exact (gasMax_second p).const_mul b
  · refine ⟨mul_nonneg pb.le (gasMax_pos p v).le,?_⟩
    rw [gasMax,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right pb.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (sq_nonneg _)))) (gasZ_pos p).le

/-- A single velocity ball suffices simultaneously for all proposed bulk velocities. -/
theorem AngularSlice.all_centers (a : AngularSlice F f) (p : 0 < β) (pb : 0 < b)
    (pc : 0 ≤ c) (pu : 0 ≤ U) (pd : 0 ≤ D) (hr : U + Real.sqrt c ≤ R)
    (large : c*F ≤ D*(1+U^2)) (d₁ : δ ≤ b*(3/(2*β)-c)) (d₂ : δ ≤ b)
    (cap : volume.real (closedBall (0 : Space) (Real.sqrt c))*D ≤ δ/2)
    (err : (2+c)*(∫ v, floorLoss R f (fun v => b*gasMax β v) v) ≤ δ/2)
    (u : Space) : 0 ≤ ∫ v, centerDefect c u f v := by
  have q := a.compare (maxwell_slice p pb) pc pu pd hr large u
  rw [gasMax_defect p] at q
  have n : 0 ≤ 1+‖u‖^2 := by positivity
  linarith only [q,d₁,mul_le_mul_of_nonneg_right d₂ (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_right cap n,mul_le_mul_of_nonneg_right err n]

/-- Actual bulk flow, computed with the full velocity density. -/
def sliceMean (f : Space → ℝ) := (∫ v, f v)⁻¹ • ∫ v, f v • v

/-- Temperature with the kinetic energy of the mean removed. -/
def sliceTemperature (m : ℝ) (f : Space → ℝ) :=
  m/(3*(∫ v, f v)) * ∫ v, ‖v-sliceMean f‖^2 * f v

theorem AngularSlice.temperature (a : AngularSlice F f) (pm : 0 < m)
    (nf : 0 < ∫ v, f v)
    (d : 0 ≤ ∫ v, centerDefect c (sliceMean f) f v) :
    m*c/3 ≤ sliceTemperature m f := by
  have i := a.defect (c:=0) le_rfl (sliceMean f)
  unfold centerDefect at i d
  simp only [sub_zero] at i
  simp only [sub_mul] at d
  rw [integral_sub i (a.mass.const_mul c),integral_const_mul] at d
  unfold sliceTemperature
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_nonneg.mp d) (by positivity))
  exact le_of_eq (by field_simp)

theorem AngularSlice.first (a : AngularSlice F f) : Integrable (fun v => f v • v) := by
  refine a.weight.mono' (a.mass.aestronglyMeasurable.smul aestronglyMeasurable_id) ?_
  filter_upwards [a.cap] with v hv
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv.1,mul_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖v‖-1)]) hv.1

/-- Uniform threshold independent of the spatial point, time and trial density. -/
theorem angular_floor_threshold (F : ℝ) (pt : 0 < T) (pm : 0 < m)
    (pb : 0 < b) (pe : 0 < ε) (et : ε < T) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ ∀ R ≥ r, ∀ f : Space → ℝ, AngularSlice F f →
      (∫ v, floorLoss R f (fun v => b*gasMax (m/(2*T)) v) v) ≤ η →
      b-ε ≤ (∫ v, f v) ∧ 0 < (∫ v, f v) ∧
      (∀ u, 0 ≤ ∫ v, centerDefect (3*(T-ε)/m) u f v) ∧
      T-ε ≤ sliceTemperature m f := by
  let β := m/(2*T)
  let c := 3*(T-ε)/m
  have p : 0 < β := by unfold β; positivity
  have pc : 0 < c := div_pos (mul_pos (by norm_num) (sub_pos.mpr et)) pm
  have gap : 0 < 3/(2*β)-c := by
    have e : 3/(2*β)-c = 3*ε/m := by unfold β c; field_simp; ring
    rw [e]
    positivity
  let δ := min (b*(3/(2*β)-c)) b
  have pd : 0 < δ := lt_min (mul_pos pb gap) pb
  let V := volume.real (closedBall (0 : Space) (Real.sqrt c))
  have pv : 0 ≤ V := measureReal_nonneg
  let D := δ/2/(1+V)
  have hd : 0 < D := by unfold D; positivity
  let U := |c*F|/D
  have pu : 0 ≤ U := by unfold U; positivity
  have large : c*F ≤ D*(1+U^2) := by
    apply (le_abs_self _).trans
    calc
      _ = D*U := by unfold U; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (U-1)]) hd.le
  have cap : V*D ≤ δ/2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (show V ≤ 1+V by linarith) hd.le)
    unfold D
    rw [mul_div_cancel₀ _ (by positivity : 1+V ≠ 0)]
  let η := min (min ε (b/2)) (δ/2/(2+c))
  refine ⟨U + Real.sqrt c,η,by positivity,by unfold η; positivity,?_⟩
  intro R hr f a h
  have n := a.number (maxwell_slice p pb).weight (maxwell_slice p pb).mass R
  rw [integral_const_mul,gasMax_mass p,mul_one] at n
  obtain ⟨⟨he,hb⟩,hd'⟩ := (and_congr_left' (le_min_iff)).mp (le_min_iff.mp h)
  have nf : 0 < ∫ v, f v := by linarith
  have all := a.all_centers p pb pc.le pu hd.le hr large (min_le_left _ _) (min_le_right _ _)
    cap (by rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < 2+c)).mp hd')
  refine ⟨by linarith,nf,all,?_⟩
  apply le_trans _ (a.temperature pm nf (all _))
  unfold c
  exact le_of_eq (by field_simp)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
