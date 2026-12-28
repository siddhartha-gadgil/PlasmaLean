/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceTime

/-! # Joint time and offset continuity before taking the trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable (σ : Detector a R)

variable (v : FlowData f α)

def window (τ : ℝ) : Set (ℝ × ℝ) := Icc τ 10 ×ˢ univ

theorem probe_lip (pb : 0 < b) (m γ t z w : ℝ) (x p : Space) :
    |probe σ t b z m γ (t,x,p) - probe σ t b w m γ (t,x,p)| ≤
      1/(b^2) * |z-w| := by
  simp only [probe,packet,profile,variance,shift,sub_self,cubic_eq le_rfl,
    zero_pow (by norm_num : 3 ≠ 0),zero_mul,add_zero]
  rw [←mul_sub,←mul_sub,←mul_sub,abs_mul,abs_mul,abs_mul]
  have d : |Spatial.clock t| ≤ 1 := by
    rw [abs_of_nonneg Spatial.clock.nonneg]
    exact Spatial.clock.le_one
  apply le_trans (mul_le_of_le_one_left (by positivity) d)
  apply le_trans (mul_le_of_le_one_left (by positivity) (σ.lx _))
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (σ.lp _))
  exact (bell_dist (by positivity : 0 < b^2) _ _).trans_eq
    (by rw [sub_sub_sub_cancel_left,abs_sub_comm w])

include v in
theorem read_lip (pb : 0 < b) (pα : 0 < α i) (t z w : ℝ) :
    dist (readAt σ f α i b t z) (readAt σ f α i b t w) ≤
      (massCap R v.M v.D * (1/(b^2))) * dist z w := by
  rw [Real.dist_eq,Real.dist_eq,mul_assoc]
  exact paired_diff σ v.profiles pb pb pα v.pM
    (fun x p _ => probe_lip σ pb _ _ _ _ _ x p)

include v in
theorem read_joint (pb : 0 < b) (pα : 0 < α i) {τ : ℝ} (pt : 0 ≤ τ) :
    ContinuousOn (fun y : ℝ × ℝ => readAt σ f α i b y.1 y.2) (window τ) := by
  let B := massCap R v.M v.D * (1/(b^2))
  have pB : 0 ≤ B := mul_nonneg (massCap_nonneg _ v.pM _) (by positivity)
  have m : Icc τ (10:ℝ) ⊆ Icc 0 10 := Icc_subset_Icc_left pt
  rw [Metric.continuousOn_iff]
  rintro ⟨T,z⟩ ⟨h,_⟩ e pe
  obtain ⟨δ,pδ,k⟩ := Metric.continuousOn_iff.mp (read_time σ v pb pα z)
    T (m h) (e/2) (by positivity)
  refine ⟨min δ ((e/2)/(B+1)),by positivity,?_⟩
  rintro ⟨t,w⟩ ⟨a,_⟩ u
  rw [Prod.dist_eq] at u
  have r := k t (m a) ((le_max_left _ _).trans_lt ((lt_min_iff.mp u).1))
  have l : dist w z < (e/2)/(B+1) := (le_max_right _ _).trans_lt (lt_min_iff.mp u).2
  have q : B * dist w z < e/2 := by
    linarith [(lt_div_iff₀ (by positivity)).mp l,dist_nonneg (x:=w) (y:=z)]
  exact (dist_triangle _ (readAt σ f α i b t z) _).trans_lt
    ((add_lt_add ((read_lip σ v pb pα t w z).trans_lt q) r).trans_eq (add_halves e))


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
