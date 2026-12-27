/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelProfileBlend

/-! # Radial calibration of electron and helium profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff

namespace Profile

/-- Physical velocity in momentum coordinates, with c = 1. -/
def speedVector (m : ℝ) (x : Space) : Space := (m+shellK m x)⁻¹ • x

variable {m cap : ℝ} (p : Profile m cap)

theorem zero_velocity (hm : 0 < m) :
    Integrable (fun x => p.density x • speedVector m x) ∧
    (∫ x, p.density x • speedVector m x) = 0 := by
  have v : Continuous (speedVector m) :=
    (Continuous.inv₀ (continuous_const.add (shellK_smooth hm).continuous)
      (fun x => (add_pos_of_pos_of_nonneg hm (shellK_nonneg m x)).ne')).smul continuous_id
  refine ⟨(p.window.smooth.continuous.smul v).integrable_of_hasCompactSupport
    p.window.compact.smul_right,?_⟩
  have eq (x : Space) : p.density (-x) • speedVector m (-x) =
      -(p.density x • speedVector m x) := by
    rw [p.window.radial (-x) x (norm_neg _)]
    simp [speedVector,shellK]
  have h := integral_neg_eq_self (fun x => p.density x • speedVector m x) volume
  simp only [eq,integral_neg] at h
  ext i
  have a := congrArg (fun z : Space => z i) h
  simp only [PiLp.neg_apply] at a
  exact neg_eq_self.mp a

theorem physical_pair (m : ℝ) (x : Space) :
    pressureAt m (shellK m x) = inner ℝ x (speedVector m x)/2 ∧
    velocityAt m (shellK m x) = m*‖speedVector m x‖^2/2 := by
  have e : (m+shellK m x)^2 = m^2+‖x‖^2 := by
    unfold shellK
    rw [add_sub_cancel,sq_sqrt (by positivity)]
  obtain ⟨u,v⟩ := mass_shell e
  rw [u,v,speedVector,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  constructor <;> simp only [inv_pow,div_eq_mul_inv,mul_inv] <;> ring

theorem physical :
    p.pressure = ∫ x, p.density x * (inner ℝ x (speedVector m x)/2) := by
  unfold pressure mean
  simp_rw [(physical_pair m _).1]

theorem physical_velocity :
    p.velocity = ∫ x, p.density x * (m*‖speedVector m x‖^2/2) := by
  unfold velocity mean
  simp_rw [(physical_pair m _).2]
end Profile

theorem actual_profiles :
    ∃ p : Calibrated, (p.high.energy-p.low.energy)/18 ∈ Ioo (1:ℝ) 1.09 ∧
      p.ash.pressure ∈ Icc 0 22.5 ∧
      ∀ u : ℝ, ∀ hu : u ∈ Icc 13 31, (p.blend hu).pressure = u ∧
        (p.blend hu).energy = mix u p.low.energy p.high.energy ∧
        (16.74 < u → 10.4334 < 2/3*(p.blend hu).velocity) := by
  obtain ⟨p⟩ := calibrated
  exact ⟨p,p.slope,p.helium.2.2,fun _ hu => ⟨(p.blend_values hu).1,
    (p.blend_values hu).2.1,p.blend_floor hu⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
