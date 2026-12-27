/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorDisk
public import PlasmaLean.Design.CircularPersistMeet

/-! # Robust return of a disk near the magnetic axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

theorem disk_return {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p)
    {V : Set Space} (ov : IsOpen V) (inc : ∀ t, circle t ∈ V) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ B in fields (target p) V, ReturnDisk B a := by
  have v₀ : VacuumField domain (target p) := toroidal_vacuum 2 p hh
  have zero (t : ℝ) : point (t,0) = circle t := by simp [point,position]
  have u (t : ℝ) (_ : t ∈ Icc (-(2*π)) (2*π)) : point (t,0) ∈ domain := by
    rw [zero]; exact circle_mem t
  have v (t : ℝ) (_ : t ∈ Icc (-(2*π)) (2*π)) : point (t,0) ∈ V := by
    rw [zero]; exact inc t
  have pos (t : ℝ) (_ : t ∈ Icc (-(2*π)) (2*π)) : 0 < angular t (target p (point (t,0))) := by
    have hd : angular t (target p (point (t,0))) = 2-cos t := by
      rw [zero,axis_field hp]
      simp [angular,tangent,coordVec]
      linear_combination (2-cos t) * sin_sq_add_cos_sq t
    linarith [cos_le_one t]
  have path : Path (target p) (2*π) 0 (fun _ => 0) := by
    refine ⟨rfl,fun t ht => ⟨?_,speed_smooth ?_ (pos t ht)⟩⟩
    · change HasDerivAt (fun _ : ℝ => (0 : Plane)) (velocity p t 0 0) t
      rw [velocity_zero hp]
      exact hasDerivAt_const _ _
    · exact (v₀.contDiffOn.contDiffAt (v₀.isOpen.mem_nhds (u t ht))).of_le (by norm_num)
  have ct : Continuous (fun y : Plane => point (0,y)) :=
    point_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨b,pb,sub⟩ := Metric.mem_nhds_iff.mp
    (ct.continuousAt (x := 0) |>.preimage_mem_nhds
      (ov.mem_nhds (show point (0,0) ∈ V by rw [zero]; exact inc 0)))
  let l := fields (target p) V ×ˢ 𝓝 (0 : Plane)
  have tz : Tendsto Prod.snd l (𝓝 (0 : Plane)) := tendsto_snd
  have ti : Tendsto Prod.fst l (fields (target p) V) := tendsto_fst
  have val : TendstoUniformlyOn Prod.fst (target p) l V :=
    Metric.tendstoUniformlyOn_iff.mpr fun e h =>
      ti.eventually (Metric.tendstoUniformlyOn_iff.mp fields_val e h)
  have der : TendstoUniformlyOn (fun z => fderiv ℝ z.1) (fderiv ℝ (target p)) l V :=
    Metric.tendstoUniformlyOn_iff.mpr fun e h =>
      ti.eventually (Metric.tendstoUniformlyOn_iff.mp fields_der e h)
  obtain ⟨ev,lim,_⟩ := joint two_pi_pos.le path v₀ ov u v pos (ti.eventually fields_vac) val der tz
  rw [path.back_eq two_pi_pos.le] at lim
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp (ev.and (lim.eventually (ball_mem_nhds _ pb)))
  obtain ⟨a,pa,ha⟩ := Metric.mem_nhds_iff.mp hQ
  refine ⟨min a b,lt_min pa pb,?_⟩
  filter_upwards [hP,fields_vac] with B hB vac
  refine ⟨lt_min pa pb,V,b,vac,min_le_right _ _,?_,fun _ m => sub m⟩
  intro y hy
  have j := h hB (ha (ball_subset_ball (min_le_left _ _) hy))
  exact ⟨j.1.1,j.2⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
