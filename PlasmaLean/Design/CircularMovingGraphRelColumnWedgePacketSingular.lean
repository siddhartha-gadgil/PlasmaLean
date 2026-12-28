/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketBox

/-! # The singular angular discrepancy and its small-ball remainder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

theorem inverse_ball {r : ℝ} (h : 0 < r) :
    (∫ p in ball (0:Space) r, invSquare p) = 4*π*r := by
  let g := (Iio r).indicator (fun t => 1/(t^2))
  have eq : (ball (0 : Space) r).indicator invSquare = fun x => g ‖x‖ := by
    ext x
    simp [indicator,g,invSquare,mem_ball]
  have rad : (∫ t in Ioi (0 : ℝ), t^2 * g t) = r := by
    have z : (fun t => t^2 * g t) = (Iio r).indicator (fun t => t^2 * (1/(t^2))) := by
      ext t
      by_cases ht : t ∈ Iio r <;> simp [g,ht]
    rw [z,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio]
    refine (setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ)) ?_).trans ?_
    · intro t ht
      simp [ht.1.ne']
    · simp [Real.volume_real_Ioo,h.le]
  rw [← integral_indicator measurableSet_ball,eq,integral_fun_norm_addHaar volume g]
  simp [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ π*4/3 by positivity),
    smul_eq_mul,rad]
  ring

theorem inv_far {ε : ℝ} (e : 0 < ε) {p : Space} (h : ε ≤ ‖p‖) :
    invSquare p ≤ 2 * w ε ‖p‖ := by
  have v := pow_le_pow_left₀ e.le h 2
  have l := e.trans_le h
  rw [invSquare,w,Compensated.w,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

def Price (α : Fin 6 → ℝ) (ε : ℝ) (ν : Fin 6 → Domain → ℝ) : Prop :=
  ∀ i, 0 < α i → ∀ z : Domain, 3/4*w ε ‖z.2.2‖ ≤ ν i z

variable {T C L R ε : ℝ} {m ν : Fin 6 → Domain → ℝ} {α : Fin 6 → ℝ}

def small (C ε : ℝ) : Space → ℝ :=
  (ball (0:Space) ε).indicator (fun p => C * invSquare p)

theorem small_integrable (C ε : ℝ) : Integrable (small C ε) :=
  (integrable_indicator_iff measurableSet_ball).2
    ((show IntegrableOn invSquare (ball (0:Space) ε) volume from AngleTest.majorant ε 1).const_mul C)

theorem small_mass (C : ℝ) (e : 0 < ε) : (∫ p, small C ε p) = C*(4*π*ε) := by
  rw [small,integral_indicator measurableSet_ball,integral_const_mul,inverse_ball e]

theorem small_nonneg (c : 0 ≤ C) (ε : ℝ) (p : Space) : 0 ≤ small C ε p :=
  indicator_nonneg (fun x _ => mul_nonneg c (inv_pos x)) p

namespace Discrepancy

variable (d : Discrepancy T L C m)
include d

theorem compare (e : 0 < ε) (h : Weight ν) (f : Price α ε ν) (i : Fin 6) (z : Domain) :
    weighted T m (singular α) i z ≤ 3 * weighted T m ν i z + small C ε z.2.2 := by
  have u := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (d.nonneg h i z)
  by_cases a : 0 < α i
  · have x : weighted T m (singular α) i z = invSquare z.2.2 * phase T m i z := by
      simp [weighted,singular,a]
    rw [x]
    by_cases j : z.2.2 ∈ ball (0:Space) ε
    · refine le_add_of_nonneg_of_le u ?_
      rw [small,indicator_of_mem j,mul_comm]
      exact mul_le_mul_of_nonneg_right (d.box i z).2 (inv_pos _)
    have y := inv_far e (show ε ≤ ‖z.2.2‖ by simpa [mem_ball] using j)
    have l : invSquare z.2.2 ≤ 3 * ν i z := by linarith [f i a z,Compensated.wp ε ‖z.2.2‖]
    refine le_add_of_le_of_nonneg ?_ (small_nonneg d.size _ _)
    rw [weighted,← mul_assoc]
    exact mul_le_mul_of_nonneg_right l (d.box i z).1
  · have x : weighted T m (singular α) i z = 0 := by simp [weighted,singular,a]
    rw [x]
    exact add_nonneg u (small_nonneg d.size _ _)

end Discrepancy

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
