/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorMaxwell

/-! # Local free-wave error from the initial curl -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

/-- Squared local curl bound from a graph representative on the comparison ball. -/
def Departure (u : MaxwellGroup.State) (a : Space) (R d : ℝ) :=
  ∃ v w : MaxwellGroup.State, Graph v w ∧ localization a R (u-v) = 0 ∧ ‖localization a R w‖^2 ≤ d

namespace Departure
variable {a : Space} {R d r t : ℝ} {u : MaxwellGroup.State}

theorem nonneg (b : Departure u a R d) : 0 ≤ d := by
  obtain ⟨_,_,_,_,e⟩ := b
  exact (sq_nonneg _).trans e

theorem mono (b : Departure u a R d) (p : r ≤ R) : Departure u a r d := by
  obtain ⟨v,w,h,l,e⟩ := b
  exact ⟨v,w,h,WaveZone.restrict_zero p l,
    (pow_le_pow_left₀ (norm_nonneg _) (WaveZone.smaller a p w) 2).trans e⟩

theorem free_bound (b : Departure u a R d) (ht : 0 ≤ t) :
    ‖localization a (R-t) (MaxwellGroup.free t u-u)‖^2 ≤ t^2*d := by
  obtain ⟨v,w,h,k,e⟩ := b
  have m := WaveZone.free_zero_on ht k
  have n := WaveZone.restrict_zero (sub_le_self R ht) k
  rw [map_sub,map_sub,sub_eq_zero] at m
  rw [map_sub,sub_eq_zero] at n
  rw [map_sub,m,n,← map_sub]
  have i := (free_cont w).intervalIntegrable (μ:=volume) 0 t
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h.derivative s) i
  rw [free_zero] at j
  rw [← j,← (localization a (R-t)).intervalIntegral_comp_comm i]
  have z : ‖∫ s in (0:ℝ)..t, localization a (R-t) (MaxwellGroup.free s w)‖ ≤
      t * ‖localization a R w‖ := by
    have c : ∀ s ∈ uIoc 0 t, ‖localization a (R-t) (MaxwellGroup.free s w)‖ ≤ ‖localization a R w‖ := by
      rw [uIoc_of_le ht]
      intro s hs
      have q := cone_norm a R hs.1.le w
      rw [sub_zero,sub_zero] at q
      exact (WaveZone.smaller a (sub_le_sub_left hs.2 R) _).trans q
    simpa [abs_of_nonneg ht,mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const c
  apply (pow_le_pow_left₀ (norm_nonneg _) z 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left e (sq_nonneg _)


theorem retarded (b : Departure u a R d) (ht : 0 ≤ t)
    {g : ℝ → MaxwellGroup.State} (c : IntervalIntegrable g volume 0 t)
    {w : ℝ → ℝ} (m : ContinuousOn w (Icc 0 t))
    (bound : ∀ s ∈ Icc 0 t, ‖localization a (R-s) (g s)‖^2 ≤ w s) :
    ‖localization a (R-t) (forced u g t-u)‖^2 ≤
      2*(∫ s in (0:ℝ)..t, w s) * t + 2*t^2*d := by
  have z : WaveZone.Stationary 0 a R := by
    refine ⟨0,0,?_,by simp,by simp⟩
    unfold Graph
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with x e
    rw [e,Pi.zero_apply,map_zero]
  have v := retarded_bound z ht c m bound
  rw [sub_zero,duhamel_int _ c,map_zero,zero_add] at v
  rw [duhamel_int _ c,add_sub_right_comm,map_add]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  have j := b.free_bound ht
  nlinarith only [j,v,sq_nonneg
    (‖localization a (R-t) (MaxwellGroup.free t u-u)‖ -
     ‖localization a (R-t) (∫ s in (0:ℝ)..t, MaxwellGroup.free (t-s) (g s))‖)]


theorem affine (b : Departure u a R d) (ht : 0 ≤ t)
    {g : ℝ → MaxwellGroup.State} (c : IntervalIntegrable g volume 0 t)
    {X : ℝ → ℝ} (m : ContinuousOn X (Icc 0 t)) {F B : ℝ}
    (bound : ∀ s ∈ Icc 0 t,
      ‖localization a (R-s) (g s)‖^2 ≤ X s * F + B) :
    ‖localization a (R-t) (forced u g t-u)‖^2 ≤
      (∫ s in (0:ℝ)..t, X s * (2*F) + (2*B+2*d)) * t := by
  refine (b.retarded (w:=fun s => X s * F + B) ht c ((m.mul continuousOn_const).add continuousOn_const) bound).trans_eq ?_
  have i := m.intervalIntegrable_of_Icc (μ:=volume) ht
  rw [intervalIntegral.integral_add (i.mul_const F) intervalIntegrable_const,
    intervalIntegral.integral_add (i.mul_const (2*F)) intervalIntegrable_const,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,smul_eq_mul]
  ring

end Departure

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
