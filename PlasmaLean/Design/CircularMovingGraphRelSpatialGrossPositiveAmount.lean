/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossPositive

/-! # A strictly positive gross count even when signed transport vanishes -/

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

theorem positive_amount {R z : ℝ → ℝ → ℝ} (e : EmbeddedTorus R z) (i : PulseSpecies) :
    0 < amount x (torusMap R z) (position i) (fun _ => 1) I := by
  let X := torusMap R z
  let q : Angle := (π,π)
  let f := integrand x X (position i) (fun _ => 1)
  have cx : ContDiff ℝ 2 X := e.toPeriodicC2Torus.contDiff_torusMap
  have c : Continuous f := continuous _ _ _ _ cx continuous_const
  obtain ⟨p,hp,v⟩ := present_normal x i (normal_ne e q)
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
  have n : q ∈ L ×ˢ L := by
    have m : π ∈ L := ⟨pi_pos,by linarith [pi_pos]⟩
    exact ⟨m,m⟩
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

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
