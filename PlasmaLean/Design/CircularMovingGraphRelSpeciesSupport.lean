/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesPropagate
public import PlasmaLean.Design.CircularMovingGraphRelMildPath
public import TauCeti.Analysis.ODE.Gronwall.Integrable
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal

/-! # Exterior cutoff and current reality for mild transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup


open Metric
open scoped NNReal

theorem current_real (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (f : Total) :
    RealCurrent (current m q pm f) := by
  filter_upwards [current_eq m q pm f,(weighted_int m q pm f).prod_right_ae] with x e i
  rw [e]
  change bar (∫ y, weighted m q f (x,y) ∂μ) = ∫ y, weighted m q f (x,y) ∂μ
  rw [← bar.integral_comp_comm i]
  apply integral_congr_ae
  filter_upwards with y
  rw [weighted,map_smul,weight,map_smul]
  suffices h : ∀ x, bar (electric x) = electric x by rw [h]
  intro x
  ext j
  rw [bar_apply]
  fin_cases j <;> simp [electric]

def outside (a : Space) (r : ℝ) : Set Phase := {z | r < dist z.1 a}

theorem outside_meas (a : Space) (r : ℝ) : MeasurableSet (outside a r) :=
  (isOpen_lt continuous_const (continuous_fst.dist continuous_const)).measurableSet

def tailPart (a : Space) (r : ℝ) (f : Total) : Total :=
  ((Lp.memLp f).indicator (outside_meas a r).nullMeasurableSet).toLp _

theorem tail_eq (a : Space) (r : ℝ) (f : Total) :
    ⇑(tailPart a r f) =ᵐ[ν] (outside a r).indicator (⇑f) :=
  MemLp.coeFn_toLp _

theorem tail_le (a : Space) (r : ℝ) (f : Total) : ‖tailPart a r f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [tail_eq a r f] with x e
  rw [e]
  by_cases h : x ∈ outside a r <;> simp [h]

def tail (a : Space) (r : ℝ) : Total →L[ℝ] Total :=
  LinearMap.mkContinuous
    { toFun := tailPart a r
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [tail_eq a r (u+v),tail_eq a r u,tail_eq a r v,
          Lp.coeFn_add u v,Lp.coeFn_add (tailPart a r u) (tailPart a r v)] with x b c d f g
        rw [b,g,Pi.add_apply,c,d]
        by_cases h : x ∈ outside a r <;> simp only [indicator,h,ite_true,ite_false,f,Pi.add_apply,add_zero]
      map_smul' := by
        intro z u
        apply Lp.ext
        filter_upwards [tail_eq a r (z • u),tail_eq a r u,
          Lp.coeFn_smul z u,Lp.coeFn_smul z (tailPart a r u)] with x b c f g
        rw [RingHom.id_apply,b,g,Pi.smul_apply,c]
        by_cases h : x ∈ outside a r <;> simp [h,f] }
    1 (fun u => (tail_le a r u).trans_eq (one_mul _).symm)

theorem tail_ae (a : Space) (r : ℝ) (f : Total) :
    ⇑(tail a r f) =ᵐ[ν] (outside a r).indicator (⇑f) := tail_eq a r f

theorem tail_zero (a : Space) (r : ℝ) (f : Total) :
    tail a r f = 0 ↔ ∀ᵐ z ∂ν, z.1 ∉ closedBall a r → f z = 0 := by
  constructor
  · intro h
    have u := tail_ae a r f
    rw [h] at u
    filter_upwards [u,Lp.coeFn_zero ℝ 1 ν] with z e b hx
    rw [indicator_of_mem (show z ∈ outside a r from lt_of_not_ge (show ¬ dist z.1 a ≤ r from hx)),b] at e
    exact e.symm
  intro h
  apply Lp.ext
  filter_upwards [h,tail_ae a r f,Lp.coeFn_zero ℝ 1 ν] with z a' e b
  rw [e,b]
  by_cases d : z ∈ outside a r
  · rw [indicator_of_mem d,a' (not_le_of_gt (show r < dist z.1 a from d))]
    rfl
  rw [indicator_of_notMem d]
  rfl

theorem tail_cont (a : Space) (f : Total) :
    Continuous (fun r => ‖tail a r f‖) := by
  have e (r : ℝ) : ‖tail a r f‖ = ∫ z, (outside a r).indicator (fun z => ‖f z‖) z ∂ν := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [tail_ae a r f] with z h
    rw [h]
    by_cases j : z ∈ outside a r <;> simp [j]
  simp_rw [e]
  rw [continuous_iff_continuousAt]
  intro r
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun t => (Lp.aestronglyMeasurable f).norm.indicator (outside_meas a t))
    ?_ (L1.integrable_coeFn f).norm ?_
  · filter_upwards with t
    filter_upwards with z
    by_cases j : z ∈ outside a t <;> simp [j]
  have z : ∀ᵐ x : Space, dist x a ≠ r :=
    ae_iff.mpr (by simpa [sphere] using Measure.addHaar_sphere volume a r)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae z] with y m
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne m with u|u
  · filter_upwards [lt_mem_nhds u] with t b
    simp [outside,not_lt.mpr u.le,not_lt.mpr b.le]
  filter_upwards [gt_mem_nhds u] with t b
  simp [outside,u,b]

theorem tail_joint (a : Space) (R : ℝ) {f : ℝ → Total} (c : Continuous f) :
    Continuous (fun t => ‖tail a (R+t) (f t)‖) := by
  rw [continuous_iff_continuousAt]
  intro t
  refine ((tail_cont a (f t)).comp (continuous_const.add continuous_id)).continuousAt.tendsto.congr_dist ?_
  have h : Tendsto (fun s => ‖f t - f s‖) (𝓝 t) (𝓝 0) := by
    simpa using (((continuous_const (y:=f t)).sub c).norm.tendsto t)
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) h
  refine (dist_norm_norm_le ..).trans ?_
  simp only [Pi.add_apply,id_eq,← map_sub]
  exact tail_le _ _ _

theorem remove_tail (a : Space) (r : ℝ) (f : Total) :
    ∀ᵐ z ∂ν, z.1 ∉ closedBall a r → (f - tail a r f) z = 0 := by
  filter_upwards [tail_ae a r f,Lp.coeFn_sub f (tail a r f)] with z e d h
  have b : z ∈ outside a r := lt_of_not_ge (show ¬dist z.1 a ≤ r from h)
  rw [d,Pi.sub_apply,e,indicator_of_mem b,sub_self]

theorem tail_lip (a : Space) (r : ℝ) {F : Total → Total} {K : ℝ≥0}
    (b : LipschitzWith K F)
    (h : ∀ w : Total, (∀ᵐ z ∂ν, z.1 ∉ closedBall a r → w z = 0) →
      ∀ᵐ z ∂ν, z.1 ∉ closedBall a r → F w z = 0) (f : Total) :
    ‖tail a r (F f)‖ ≤ K * ‖tail a r f‖ := by
  have i := (tail_zero _ _ _).mpr (h _ (remove_tail a r f))
  have u := b.norm_sub_le f (f-tail a r f)
  rw [sub_sub_cancel] at u
  refine le_trans ?_ u
  have j : ‖tail a r (F f - F (f-tail a r f))‖ ≤ ‖F f - F (f-tail a r f)‖ := tail_le ..
  rwa [map_sub,i,sub_zero] at j
