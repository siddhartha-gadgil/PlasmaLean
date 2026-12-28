/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarBlurTransfer

/-! # A normalized volume current and its spatial average -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



open MeteredRun
variable {A J : Space → Space}

/-- Normalized longitudinal current before conversion to SI. The
normalization by area accounts for pullback of the one-form and the
factor of length in the winding reference current. -/
def volumeTest (Λ : ℝ) (J A : Space → Space) :=
  (Λ^2)⁻¹ * ∫ x, ⟪J x,A (Dilation.back Λ x)⟫

theorem detector_shift (a : UniformContinuous A) (p : 0 < U) :
    ∀ᶠ Λ : ℝ in atTop, ∀ x y : Space, ‖y‖ ≤ 1 →
      ‖A (Dilation.back Λ (x-y)) - A (Dilation.back Λ x)‖ ≤ U := by
  obtain ⟨δ,h,d⟩ := Metric.uniformContinuous_iff.mp a U p
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (1/δ)] with Λ pl big x y hy
  rw [← dist_eq_norm]
  apply (d _).le
  rw [Dilation.back,Dilation.back,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr pl).le,
    dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact (inv_mul_lt_iff₀ pl).mpr (hy.trans_lt ((div_lt_iff₀ h).mp big))

theorem blur_near (w : Device τ b) (c : Continuous A) (k : HasCompactSupport A)
    (p : 0 ≤ C) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ Λ : ℝ in atTop, ∀ J : Space → Space, Measurable J → (∀ x, ‖J x‖ ≤ C) →
      (∀ᵐ x, x ∉ collar w.v Λ 13 → J x = 0) →
      |volumeTest Λ (blur J) A - volumeTest Λ J A| < δ := by
  obtain ⟨M,q,u⟩ := collar_volume w (by norm_num : (0:ℝ) ≤ 13)
  let η := δ/(C*M+1)
  have ph : 0 < η := by unfold η; positivity
  have eq : η * (C*M+1) = δ := div_mul_cancel₀ _ (by positivity)
  filter_upwards [u,detector_shift (k.uniformContinuous_of_continuous c) ph,
    eventually_gt_atTop (0:ℝ)] with Λ bound shift pl J m b off
  have i : Integrable (fun x => A (Dilation.back Λ x)) :=
    (c.integrable_of_hasCompactSupport k).comp_smul (inv_ne_zero pl.ne')
  have h := blur_cost m b (c.comp (show Continuous (Dilation.back Λ) by
    unfold Dilation.back; fun_prop)) i (collar_compact w.v pl 13) off shift
  rw [volumeTest,volumeTest,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (Λ^2)⁻¹)]
  have d : |(∫ x, ⟪blur J x,A (Dilation.back Λ x)⟫) - (∫ x, ⟪J x,A (Dilation.back Λ x)⟫)| ≤
      C*η*(Λ^2*M) := h.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (Λ^2)⁻¹))
  rw [inv_mul_lt_iff₀ (by positivity : 0 < Λ^2)]
  have z : C * η * M < δ := by linarith
  nlinarith [mul_lt_mul_of_pos_left z (sq_pos_of_pos pl)]

theorem blur_off_collar (w : Device τ b) {Λ : ℝ}
    (off : ∀ᵐ x, x ∉ collar w.v Λ 13 → J x = 0)
    {x : Space} (h : x ∉ collar w.v Λ 14) : blur J x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [(measurePreserving_add_right volume x).quasiMeasurePreserving.ae off] with y b
  change weights y • J (y+x) = 0
  by_cases k : weights y = 0
  · rw [k,zero_smul]
  have d : dist x (y+x) ≤ 1 := by rw [dist_comm,dist_eq_norm,add_sub_cancel_right]; exact weights_inside k
  have u : y+x ∉ collar w.v Λ 13 := by
    intro z
    apply h
    rw [show (14:ℝ) = 1+13 by norm_num]
    exact cthickening_cthickening_subset (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (0:ℝ) ≤ 13) _ (mem_cthickening_of_dist_le _ _ _ _ z d)
  rw [b u,smul_zero]

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)

theorem density_off {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ x, x ∉ collar w.v Λ 13 → density r t x = 0 := by
  filter_upwards [r.local_current ht] with x h g
  rw [density,h g,map_zero]

theorem volumeTest_blur (i : Integrable A) (pl : 0 < Λ)
    (sep : Disjoint (sheetBand w.Ψ w.i Λ 14) (sheetBand w.Ψ w.o Λ 14))
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    volumeTest Λ (blur (density r t)) A =
      bandTest w.Ψ w.i 14 Λ (blur (density r t)) A +
        bandTest w.Ψ w.o 14 Λ (blur (density r t)) A := by
  have a : Integrable (fun x => ⟪blur (density r t) x,A (Dilation.back Λ x)⟫) volume :=
    int_pairing (blur_density r t) (blur_bound (density_le r t))
      (i.comp_smul (inv_ne_zero pl.ne'))
  let f x := ⟪blur (density r t) x,A (Dilation.back Λ x)⟫
  have off : ∀ x ∉ sheetBand w.Ψ w.i Λ 14 ∪ sheetBand w.Ψ w.o Λ 14, f x = 0 := by
    intro z h
    have b : z ∉ collar w.v Λ 14 := fun a => h (collar_in_bands w pl 14 a)
    unfold f
    rw [blur_off_collar w (density_off r ht) b,inner_zero_left]
  rw [volumeTest,bandTest,bandTest,← mul_add,← setIntegral_union sep
    ((device_outer w).compact_band Λ 14).measurableSet a.integrableOn a.integrableOn]
  exact congrArg ((Λ^2)⁻¹ * ·) (setIntegral_eq_integral_of_forall_compl_eq_zero off).symm

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
