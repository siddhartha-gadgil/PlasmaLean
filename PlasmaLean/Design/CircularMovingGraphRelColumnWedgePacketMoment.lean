/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketEnvelope

/-! # Three-dimensional particle discrepancy densities and fluxes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

def density (T : ℝ) (m ν : Fin 6 → Domain → ℝ) (y : ℝ × Space) :=
  ∑ i, ∫ p, weighted T m ν i (y.1,y.2,p)

def flux (T : ℝ) (m ν : Fin 6 → Domain → ℝ) (y : ℝ × Space) :=
  ∑ i, ∫ p, weighted T m ν i (y.1,y.2,p) • Average.V (masses i) p

def Limit (L v : ℝ) : Prop :=
  v ∈ Ico 0 1 ∧ ∀ i p, ‖p‖ ≤ L → ‖Average.V (masses i) p‖ ≤ v

theorem speed_limit (L : ℝ) : ∃ v, Limit L v := by
  let b : ContDiffBump (0 : Space) := ⟨|L|+1,|L|+2,by positivity,by linarith⟩
  obtain ⟨v,h,u⟩ := Pulse.Spatial.speed_margin (w := fun _ => ⇑b) masses_pos
    (fun _ => b.hasCompactSupport)
  refine ⟨v,h,fun i p hp => ?_⟩
  have z : b p = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
    (hp.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))))
  exact u (i,p) (show b p ≠ 0 by rw [z]; exact one_ne_zero)

variable {T C L R ε : ℝ} {m ν : Fin 6 → Domain → ℝ} {α : Fin 6 → ℝ}

namespace Discrepancy
variable (w : Discrepancy T L C m)
include w

theorem density_nonneg (h : Weight ν) (y : ℝ × Space) : 0 ≤ density T m ν y :=
  Finset.sum_nonneg fun i _ => integral_nonneg fun _ => w.nonneg h i _

theorem density_bound (h : Weight ν) (y : ℝ × Space) : density T m ν y ≤ budget L C :=
  Finset.sum_le_sum fun i _ => w.mass_le h i y.1 y.2

theorem measure_density (h : Weight ν) : Measurable (density T m ν) := by
  unfold density
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have q : Measurable (fun z : (ℝ × Space) × Space =>
      weighted T m ν i (z.1.1,z.1.2,z.2)) :=
    (w.measurable h i).comp (by fun_prop)
  exact q.stronglyMeasurable.integral_prod_right'.measurable

theorem measure_flux (h : Weight ν) : Measurable (flux T m ν) := by
  unfold flux
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have q : Measurable (fun z : (ℝ × Space) × Space =>
      weighted T m ν i (z.1.1,z.1.2,z.2) • Average.V (masses i) z.2) :=
    ((w.measurable h i).comp (by fun_prop)).smul
      ((Average.V_smooth (masses_pos i)).continuous.measurable.comp measurable_snd)
  exact q.stronglyMeasurable.integral_prod_right'.measurable

theorem density_zero (ν : Fin 6 → Domain → ℝ) {y : ℝ × Space} (u : y.1 ≤ |y.2 2|) :
    density T m ν y = 0 := by
  exact Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae
    (ae_of_all _ fun p => w.wedge_zero ν i (y.1,y.2,p) u)

theorem flux_zero (ν : Fin 6 → Domain → ℝ) {y : ℝ × Space} (u : y.1 ≤ |y.2 2|) :
    flux T m ν y = 0 := by
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
  change weighted T m ν i (y.1,y.2,p) • _ = (0 : Space)
  rw [w.wedge_zero ν i (y.1,y.2,p) u,zero_smul]

theorem flux_speed {v : ℝ} (s : Limit L v) (h : Weight ν) (y : ℝ × Space) :
    ‖flux T m ν y‖ ≤ v * density T m ν y := by
  rw [flux,density,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (w.velocity_fiber h i y.1 y.2).norm ((w.fiber h i y.1 y.2).const_mul _) fun p => ?_)
  rw [norm_smul,Real.norm_of_nonneg (w.nonneg h i _),mul_comm]
  by_cases u : ‖p‖ ≤ L
  · exact mul_le_mul_of_nonneg_right (s.2 i p u) (w.nonneg h i _)
  · rw [w.outside ν i (y.1,y.2,p) (lt_of_not_ge u),mul_zero,mul_zero]

theorem flux_le (h : Weight ν) (y : ℝ × Space) : ‖flux T m ν y‖ ≤ density T m ν y := by
  obtain ⟨v,s⟩ := speed_limit L
  exact (w.flux_speed s h y).trans
    (mul_le_of_le_one_left (w.density_nonneg h y) s.1.2.le)

end Discrepancy

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
