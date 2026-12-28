/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialTest

/-! # A bounded primitive comparing narrow and broad openings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


def slit : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def primitive (s : ℝ) := ∫ u in (0:ℝ)..s, slit u

theorem primitive_deriv (s : ℝ) : HasDerivAt primitive (slit s) s :=
  intervalIntegral.integral_hasDerivAt_right (slit.continuous.intervalIntegrable _ _)
    (slit.continuous.stronglyMeasurableAtFilter _ _) slit.continuous.continuousAt

theorem primitive_smooth : ContDiff ℝ ∞ primitive := by
  rw [contDiff_infty_iff_deriv,show deriv primitive = slit from funext
    (fun s => (primitive_deriv s).deriv)]
  exact ⟨fun s => (primitive_deriv s).differentiableAt,slit.contDiff⟩

def primitiveCap := ∫ u, ‖slit u‖

theorem primitiveCap_pos : 0 ≤ primitiveCap := integral_nonneg fun _ => norm_nonneg _

theorem primitive_bound (s t : ℝ) : ‖primitive s - primitive t‖ ≤ primitiveCap := by
  rw [primitive,primitive,intervalIntegral.integral_interval_sub_left
    (slit.continuous.intervalIntegrable _ _) (slit.continuous.intervalIntegrable _ _)]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_le_integral slit.integrable.norm (ae_of_all _ fun _ => norm_nonneg _))

theorem primitive_flat {s t : ℝ} (k : (2 ≤ s ∧ 2 ≤ t) ∨ (s ≤ -2 ∧ t ≤ -2)) :
    primitive s - primitive t = 0 := by
  rw [primitive,primitive,intervalIntegral.integral_interval_sub_left
    (slit.continuous.intervalIntegrable _ _) (slit.continuous.intervalIntegrable _ _)]
  refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
  intro u hu
  apply slit.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs]
  change 2 ≤ |u|
  rcases k with k | k
  · exact (le_min k.2 k.1).trans (hu.1.trans (le_abs_self _))
  exact (le_neg.mpr (hu.2.trans (max_le k.2 k.1))).trans (neg_le_abs _)

def opening (z b h : ℝ) (x : Space) :=
  primitive ((x 1-z)/b) - primitive ((x 1-z)/(h/2))

def kernel (z b : ℝ) (x : Space) := slit ((x 1-z)/b) * b⁻¹

theorem kernel_pos (hb : 0 < b) (x : Space) : 0 ≤ kernel z b x :=
  mul_nonneg slit.nonneg (inv_nonneg.mpr hb.le)

theorem kernel_one (hb : 0 < b) (hx : |x 1-z| ≤ b) : kernel z b x = b⁻¹ := by
  have eq : (x 1-z)/b ∈ closedBall (0:ℝ) slit.rIn := by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_div,abs_of_pos hb]
    exact (div_le_one hb).mpr hx
  rw [kernel,slit.one_of_mem_closedBall eq,one_mul]

theorem kernel_top (hh : 0 < h) (x : Space) : kernel z (h/2) x ≤ 2/h := by
  rw [kernel,show 2/h = (h/2)⁻¹ by ring]
  exact mul_le_of_le_one_left (by positivity) slit.le_one

theorem kernel_zero (hh : 0 < h) (hx : h ≤ |x 1-z|) : kernel z (h/2) x = 0 := by
  have eq : slit.rOut ≤ dist ((x 1-z)/(h/2)) 0 := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos (half_pos hh)]
    exact (le_div_iff₀ (half_pos hh)).mpr ((show slit.rOut * (h/2) = h from show 2*(h/2)=h by ring).le.trans hx)
  rw [kernel,slit.zero_of_le_dist eq,zero_mul]

theorem opening_off (p : 0 < b) (bh : b ≤ h) (hx : 2*h ≤ |x 1-z|) :
    opening z b h x = 0 := by
  have ph := p.trans_le bh
  apply primitive_flat
  rcases le_abs.mp hx with k|k
  · left
    rw [le_div_iff₀ p,le_div_iff₀ (half_pos ph)]
    constructor <;> linarith
  right
  rw [div_le_iff₀ p,div_le_iff₀ (half_pos ph)]
  constructor <;> linarith

theorem opening_smooth (z b h : ℝ) : ContDiff ℝ ∞ (opening z b h) :=
  (primitive_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Space => (x 1-z)/b))).sub
    (primitive_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Space => (x 1-z)/(h/2))))

def coord : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1

theorem opening_deriv (z b h : ℝ) (x : Space) :
    HasFDerivAt (opening z b h) (kernel z b x • coord - kernel z (h/2) x • coord) x := by
  have e (d : ℝ) : HasFDerivAt (fun y : Space => primitive ((y 1-z)/d))
      (kernel z d x • coord) x := by
    simp only [kernel,div_eq_mul_inv,mul_smul]
    exact (primitive_deriv _).comp_hasFDerivAt x
      ((coord.hasFDerivAt.sub_const z).mul_const d⁻¹)
  exact (e b).sub (e (h/2))

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
