/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossSphereNormal

/-! # Strict count on any chart with a regular interior point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Gross
open Real

variable {a : Rel.Kernel.Preparation} {c : ℝ} (x : Rel.Kernel.Zone a c 1)

variable (X : Angle → Space) (cx : ContDiff ℝ 2 X) (q : Angle)
    (n : q ∈ Ioo (0:ℝ) (2*π) ×ˢ Ioo (0:ℝ) (2*π)) (nq : normal X q ≠ 0)

include cx n nq

theorem chart_positive (i : PulseSpecies) :
    0 < amount x X (position i) (fun _ => 1) I := by
  let f := integrand x X (position i) (fun _ => 1)
  have c : Continuous f := continuous _ _ _ _ cx continuous_const
  obtain ⟨p,hp,v⟩ := present_normal x i nq
  have pos : 0 < f (q,0,p) := by
    change 0 < |density x (position i) (0,p)| * (|(1:ℝ)| * |⟪_,_⟫|)
    rw [abs_one,one_mul]
    exact mul_pos (abs_pos.mpr hp.ne') (abs_pos.mpr v)
  have d : Continuous (fun t : ℝ => f (q,t,p)) := c.comp (by fun_prop)
  have u := (d.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (lt_mem_nhds pos)
  have a : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0:ℝ) 5 := Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨t,⟨ht,h⟩,pt⟩ := (a.and u).exists
  let L := Ioo (0:ℝ) (2*π)
  let U := (L ×ˢ L) ×ˢ (Ioo (0:ℝ) 10 ×ˢ (univ : Set Space))
  have o : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).prod (isOpen_Ioo.prod isOpen_univ)
  have m : (Function.support f ∩ U).Nonempty :=
    ⟨(q,t,p),ne_of_gt pt,n,⟨ht,by linarith⟩,mem_univ p⟩
  have j : U ⊆ window I := Set.prod_mono
    (Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self)
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (nonneg _ _ _ _))
    (integrable _ _ _ _ cx continuous_const measurableSet_Icc)).mpr
  exact ((c.isOpen_support.inter o).measure_pos volume m).trans_le
    (measure_mono (inter_subset_inter_right _ j))

theorem chart_large
    (A : Set Space) (M : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : PulseSpecies,
      M * (d^3 * initial A i) <
        d^2 * amount x X (position i) (fun _ => 1) I := by
  have h (i : PulseSpecies) : ∀ᶠ d : ℝ in 𝓝[>] 0, d * (M * initial A i) <
      amount x X (position i) (fun _ => 1) I := by
    have cq : Continuous (fun d : ℝ => d * (M * initial A i)) := by fun_prop
    have p : 0 * (M * initial A i) <
        amount x X (position i) (fun _ => 1) I := by
      simpa using chart_positive x X cx q n nq i
    exact (cq.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (gt_mem_nhds p)
  have p : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  filter_upwards [p,h .deuterium,h .tritium,h .electron] with d pd k l m i
  rw [show M * (d^3 * initial A i) = d^2*(d*(M*initial A i)) from by ring]
  exact mul_lt_mul_of_pos_left (by cases i <;> assumption) (sq_pos_of_pos pd)

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
