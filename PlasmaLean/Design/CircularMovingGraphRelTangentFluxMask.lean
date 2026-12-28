/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxCutoff
public import PlasmaLean.Design.CircularMovingGraphRelTangentColumn

/-! # Spatial test supported in a thickened patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


def cap (pr : 0 < R) : ContDiffBump (0:Space) := ⟨R,R+1,pr,lt_add_one _⟩

def strip (pr : 0 < R) (z b h : ℝ) := (⇑(cap pr)) * opening z b h

variable (pr : 0 < R)

theorem strip_smooth : ContDiff ℝ ∞ (strip pr z b h) :=
  (cap pr).contDiff.mul (opening_smooth z b h)

theorem strip_compact : HasCompactSupport (strip pr z b h) :=
  (cap pr).hasCompactSupport.mul_right

theorem strip_norm (x : Space) : ‖strip pr z b h x‖ ≤ primitiveCap := by
  rw [strip,Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (cap pr).nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cap pr).le_one).trans (primitive_bound _ _)

theorem cap_off (hx : x ∉ closedBall (0:Space) (R+1)) : cap pr x = 0 :=
  (cap pr).zero_of_le_dist (le_of_not_ge (fun h => hx (mem_closedBall.mpr h)))

theorem strip_off (pb : 0 < b) (bh : b ≤ h) (hx : x ∉ patch (R+1) z (2*h)) :
    strip pr z b h x = 0 := by
  rw [strip,Pi.mul_apply]
  by_cases k : x ∈ closedBall (0:Space) (R+1)
  · rw [opening_off pb bh (le_of_not_ge fun h => hx ⟨k,h⟩),mul_zero]
  rw [cap_off pr k,zero_mul]

theorem strip_deriv (z b h : ℝ) (x v : Space) :
    fderiv ℝ (strip pr z b h) x v =
      cap pr x * (kernel z b x - kernel z (h/2) x) * v 1 +
      opening z b h x * fderiv ℝ (cap pr) x v := by
  have i : ContDiff ℝ ∞ (cap pr) := (cap pr).contDiff
  have d := ((i.differentiable (by simp) x).hasFDerivAt.mul (opening_deriv z b h x)).fderiv
  rw [strip,d]
  change cap pr x * (kernel z b x * v 1 - kernel z (h/2) x * v 1) +
    opening z b h x * fderiv ℝ (cap pr) x v = _
  ring

theorem cap_bound : ∃ C ≥ (0:ℝ), ∀ x, ‖fderiv ℝ (cap pr) x‖ ≤ C := by
  have c : ContDiff ℝ ∞ (cap pr) := (cap pr).contDiff
  obtain ⟨C,g⟩ := ((cap pr).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (c.continuous_fderiv (by simp))
  exact ⟨C,(norm_nonneg _).trans (g 0),g⟩

theorem derivative_off (pb : 0 < b) (bh : b ≤ h) (hx : x ∉ patch (R+1) z (2*h)) :
    fderiv ℝ (strip pr z b h) x = 0 := by
  have h₀ := (patch_compact _ _ _).isClosed.isOpen_compl.mem_nhds hx
  have e : strip pr z b h =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h₀] with y hy
    exact strip_off pr pb bh hy
  rw [e.fderiv_eq]
  simp

theorem lower (pb : 0 < b) (hx : x ∈ patch R z b) :
    cap pr x * kernel z b x = b⁻¹ := by
  rw [(cap pr).one_of_mem_closedBall hx.1,kernel_one pb hx.2,one_mul]

theorem upper (ph : 0 < h) (x : Space) :
    cap pr x * kernel z (h/2) x ≤ (patch (R+1) z h).indicator (fun _ => 2/h) x := by
  by_cases m : x ∈ patch (R+1) z h
  · rw [indicator_of_mem m]
    exact (mul_le_of_le_one_left (kernel_pos (half_pos ph) _) (cap pr).le_one).trans
      (kernel_top ph _)
  rw [indicator_of_notMem m]
  by_cases k : x ∈ closedBall (0:Space) (R+1)
  · rw [kernel_zero ph (le_of_not_ge fun g => m ⟨k,g⟩),mul_zero]
  rw [cap_off pr k,zero_mul]

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
