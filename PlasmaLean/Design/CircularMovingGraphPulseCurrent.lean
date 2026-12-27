/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseMount

/-! # Dilation of finite-radius winding current densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped ContDiff Interval

variable {L ρ : ℝ}

/-- The disk coordinates scale exactly with the wire radius. -/
theorem disk_dilate (pl : 0 < L) (ρ : ℝ) :
    closedBall (0 : DiskPoint) (L*ρ) = (fun p => L • p) '' closedBall (0 : DiskPoint) ρ := by
  have eq (p : DiskPoint) : L • p ∈ closedBall (0 : DiskPoint) (L*ρ) ↔ p ∈ closedBall 0 ρ := by
    rw [mem_closedBall,mem_closedBall,dist_zero_right,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos pl,mul_le_mul_iff_right₀ pl]
  ext p
  constructor
  · intro h
    exact ⟨L⁻¹ • p,(eq _).mp (by rwa [smul_inv_smul₀ pl.ne']),smul_inv_smul₀ pl.ne' _⟩
  · rintro ⟨p,hp,rfl⟩
    exact (eq p).mpr hp

/-- The inverse-radius integral scales linearly because the disk is two-dimensional. -/
theorem diskMass_dilate (pl : 0 < L) (R ρ : ℝ) :
    diskMass (L*R) (L*ρ) = L * diskMass R ρ := by
  let D := L • ContinuousLinearMap.id ℝ DiskPoint
  have inj : Function.Injective (fun x : DiskPoint => L • x) := by
    intro x y e
    simpa only [inv_smul_smul₀ pl.ne'] using congrArg (fun z : DiskPoint => L⁻¹ • z) e
  have dd (x) (_hx : x ∈ closedBall (0 : DiskPoint) ρ) :
      HasFDerivWithinAt (fun y => L • y) D (closedBall 0 ρ) x :=
    D.hasFDerivAt.hasFDerivWithinAt
  have det : D.det = L ^ 2 := by
    change LinearMap.det (L • LinearMap.id : DiskPoint →ₗ[ℝ] DiskPoint) = _
    simp [LinearMap.det_smul,DiskPoint]
  rw [diskMass,diskMass,disk_dilate pl,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall dd inj.injOn,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x _
  dsimp only
  rw [det,abs_of_nonneg (sq_nonneg _),smul_eq_mul,PiLp.smul_apply,smul_eq_mul,← mul_add,
    mul_inv_rev]
  field_simp

namespace Mount
variable (m : Mount)

/-- Increase the current in the same proportion as the wire radius. -/
theorem density_dilate (pl : 0 < L) (ρ I : ℝ) (p : DiskPoint) :
    (m.dilate pl).density (L*ρ) (L*I) (L • p) = L⁻¹ * m.density ρ I p := by
  simp only [density,dilate,diskMass_dilate pl,PiLp.smul_apply,smul_eq_mul,← mul_add,
    mul_div_mul_left _ _ pl.ne',div_eq_mul_inv,mul_inv_rev]
  ring

private theorem path_mem {p : DiskPoint} {t : ℝ}
    (hp : p ∈ closedBall 0 ρ) (ht : t ∈ Ico 0 (2*π)) : m.path p t ∈ m.conductor ρ := by
  obtain ⟨x,hx⟩ := split3_bijective.surjective (p,t)
  refine ⟨x,?_,by simp only [chart,hx]⟩
  change split3 x ∈ cylinder ρ
  rw [hx]
  exact ⟨hp,ht⟩

/-- On and off the conductor the Cartesian density obeys the same law. -/
theorem volumeCurrent_dilate (pl : 0 < L) (h : ρ < m.R) (I : ℝ) (y : Space) :
    (m.dilate pl).volumeCurrent (L*ρ) (L*I) (L • y) = L⁻¹ • m.volumeCurrent ρ I y := by
  by_cases hy : y ∈ m.conductor ρ
  · obtain ⟨x,hx,rfl⟩ := hy
    have hp : (split3 x).1 ∈ closedBall (0 : DiskPoint) ρ := hx.1
    have hs : L • (split3 x).1 ∈ closedBall (0 : DiskPoint) (L*ρ) := by
      rw [disk_dilate pl]
      exact mem_image_of_mem _ hp
    have hr : L*ρ < (m.dilate pl).R := mul_lt_mul_of_pos_left h pl
    rw [m.current_chart h I hx,chart,← m.path_dilate pl,
      (m.dilate pl).current_on_path hr _ hs hx.2,current,current,m.density_dilate,smul_smul]
    rfl
  · have off : L • y ∉ (m.dilate pl).conductor (L*ρ) := by
      rintro ⟨x,hx,eq⟩
      have hp : (split3 x).1 ∈ closedBall (0 : DiskPoint) (L*ρ) := hx.1
      rw [disk_dilate pl] at hp
      obtain ⟨p,mp,ep⟩ := hp
      rw [chart,← ep,m.path_dilate pl] at eq
      have e : m.path p (split3 x).2 = y := by
        simpa only [inv_smul_smul₀ pl.ne'] using congrArg (fun z : Space => L⁻¹ • z) eq
      exact hy (e ▸ m.path_mem mp hx.2)
    rw [current_off _ _ off,current_off _ _ hy,smul_zero]

end Mount

/-- Complete Cartesian current of the enlarged collection of windings. -/
theorem totalCurrent_dilate {N : ℕ} (m : Fin N → Mount) (pl : 0 < L)
    (h : ∀ i, ρ < (m i).R) (amps : Fin N → ℝ) :
    totalCurrent (fun i => (m i).dilate pl) (L*ρ) (fun i => L*amps i) =
      fun x => L⁻¹ • totalCurrent m ρ amps (L⁻¹ • x) := by
  funext x
  simp only [totalCurrent,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [smul_inv_smul₀ pl.ne'] using
    (m i).volumeCurrent_dilate pl (h i) (amps i) (L⁻¹ • x)

end PlasmaLean.Circular.CoilControl
