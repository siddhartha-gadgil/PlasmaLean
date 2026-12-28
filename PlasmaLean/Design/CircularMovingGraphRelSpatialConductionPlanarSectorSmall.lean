/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorRemainder

/-! # Quadratic smallness through truncation of the singular angular moment -/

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


variable {Y G : ℝ × ℝ → ℝ} {W : Space → ℝ} {A K : ℝ}

/-- A cutoff is fixed first, so no rate is required for the ballistic
approximation. The time factor controls the feedback contribution. -/
theorem fan_small (pt : 0 < T) (pA : 0 ≤ A) (pC : 0 ≤ C)
    (a : Measurable W) (b : IntegrableOn W (closedBall 0 L))
    (g : ∀ h, IntegrableOn G (front h))
    (small : Tendsto (fun h : ℝ => (∫ z in front h, G z)/h^2) (𝓝[>] 0) (𝓝 0))
    (bd : ∀ U ≥ (0:ℝ), ∀ h ≤ T, ∀ᵐ z ∂volume.restrict (front h),
      |Y z| ≤ (K+U)*G z + (A*h + C*tail W L U)) :
    Tendsto (fun h : ℝ => (∫ z in front h, Y z)/h^2) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hd
  have e := half_pos hd
  have lim := (tail_limit a b).const_mul (2*C)
  rw [mul_zero] at lim
  obtain ⟨U,pU,k⟩ := ((eventually_ge_atTop 0).and (lim.eventually_lt_const e)).exists
  have z : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t := (small.const_mul (K+U)).add (z.const_mul (2*A))
  rw [mul_zero,mul_zero,add_zero] at t
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pt),
    t.eventually_lt_const e] with h ph ht v
  have p : 0 < h := ph
  have l : h < T := ht
  have j := (g h).integrable.const_mul (K+U)
  have n := (integrableOn_const (C:=A*h + C*tail W L U) (front_finite h).ne).integrable
  have u := abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (j.add n) (bd U pU h l.le))
  rw [integral_add' j n,integral_const_mul,setIntegral_const,smul_eq_mul] at u
  have tailPos : 0 ≤ tail W L U := integral_nonneg (indicator_nonneg fun _ _ => abs_nonneg _)
  have v₀ := u.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (front_area p.le)
      (add_nonneg (mul_nonneg pA p.le) (mul_nonneg pC tailPos))) _)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (sq_pos_of_pos p)]
  refine (div_le_div_of_nonneg_right v₀ (sq_nonneg _)).trans_lt ?_
  apply lt_of_eq_of_lt _ ((add_lt_add v k).trans_eq (add_halves δ))
  field_simp
  ring

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
