/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeShape

/-! # Cutting a supporting probe down to the requested vessel patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D U W : Set Space} {z X : Space} {M R k δ : ℝ}

/-- At a contact of a regular closed region positivity persists
on a positive-volume part of the region. -/
theorem contact_mass (d : IsCompact D) (j : z ∈ closure (interior D))
    {f : Space → ℝ} (c : Continuous f) (n : ∀ x, 0 ≤ f x) (h : 0 < f z) :
    0 < ∫ x in D, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ n)
    (c.continuousOn.integrableOn_compact d)]
  have o : IsOpen {x | 0 < f x} := isOpen_lt continuous_const c
  have s := mem_closure_iff_nhds.mp j _ (o.mem_nhds h)
  exact ((o.inter isOpen_interior).measure_pos volume s).trans_le
    (measure_mono fun x hx => ⟨ne_of_gt hx.1,interior_subset hx.2⟩)

/-- Local version of the exponential probe, supported in an arbitrary
open patch containing the contact. It gains a factor k even with a
variable direction of the vector being tested. -/
theorem edge_probe (d : IsCompact D) (j : z ∈ closure (interior D))
    (b : ∀ x ∈ D, 2 * ⟪X,x-z⟫ ≤ ‖x-z‖^2)
    (o : IsOpen U) (u : z ∈ U) (m : 0 ≤ M) (q : 0 < δ) (l : 0 < k) :
    ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ x, 0 ≤ g x) ∧ 0 < (∫ x in D, g x) ∧ (∫ x, g x) ≤ 2 * (∫ x in D, g x) ∧
      ∀ x ∈ D, ∀ J : Space, ‖J‖ ≤ M → δ ≤ ⟪X,J⟫ →
        g x * (k * (δ/2)) ≤ fderiv ℝ g x J := by
  obtain ⟨R,p,s,e⟩ := local_radius o u m q
  obtain ⟨f,c,n,h,a,v⟩ := shape b p e q l
  have i := contact_mass d j c.continuous n h
  obtain ⟨r,pr,w⟩ := near_mass d c.continuous i
  obtain ⟨χ,sc,rg,one,kχ,uχ⟩ := (d.inter_right isClosed_closedBall
    (t:=closedBall z R)).exists_contDiff_cutoff_eventuallyEq_one (o.inter isOpen_thickening)
      (subset_inter (inter_subset_right.trans s)
        (inter_subset_left.trans (self_subset_thickening pr D)))
  have y (x : Space) : χ x ∈ Icc (0:ℝ) 1 := rg (mem_range_self _)
  let g (x : Space) := χ x * f x
  have eq (x) (hx : x ∈ D) : g =ᶠ[𝓝 x] f := by
    by_cases h : x ∈ closedBall z R
    · filter_upwards [one x ⟨hx,h⟩] with z hz
      simp [g,hz]
    filter_upwards [a x hx h] with z hz
    simp [g,hz]
  have id : (∫ x in D, g x) = ∫ x in D, f x :=
    setIntegral_congr_fun d.measurableSet fun x hx => (eq x hx).eq_of_nhds
  refine ⟨g,sc.mul c,kχ.mul_right,tsupport_mul_subset_left.trans (uχ.trans inter_subset_left),
    fun x => mul_nonneg (y x).1 (n x),id.symm ▸ i,?_,?_⟩
  · have t : (∫ x in thickening r D, g x) = ∫ x, g x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [show g x = χ x * f x from rfl,
        image_eq_zero_of_notMem_tsupport (fun h => hx (uχ h).2),zero_mul]
    rw [← t,id]
    apply le_trans _ w.le
    exact integral_mono ((sc.mul c).continuous.integrable_of_hasCompactSupport
      kχ.mul_right).integrableOn ((c.continuous.continuousOn.integrableOn_compact
      d.cthickening).mono_set (thickening_subset_cthickening _ _))
      (fun x => mul_le_of_le_one_left (n x) (y x).2)
  intro x hx J mj l
  rw [(eq x hx).eq_of_nhds,(eq x hx).fderiv_eq]
  by_cases h : x ∈ closedBall z R
  · exact v x h J mj l
  rw [(a x hx h).eq_of_nhds,(a x hx h).fderiv_eq]
  simp

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
