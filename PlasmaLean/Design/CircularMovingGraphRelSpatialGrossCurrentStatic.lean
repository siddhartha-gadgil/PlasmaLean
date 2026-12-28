/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentBasis

/-! # Removing support restrictions from the weak balance inside a window -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable (e : Evolution D W A M ρ S J)
variable {f : ℝ × Space → ℝ} {F : C(Space,Space)}

def fixed (g : Space → ℝ) (z : ℝ × Space) := g z.2

def slope (D : Set Space) (g : Space → ℝ) (J : ℝ → Space → Space) (t : ℝ) :=
  ∫ x in D, fderiv ℝ g x (J t x)

include e

theorem Evolution.continuous (c : ContDiff ℝ ∞ f) : ContinuousOn (value D f ρ) I := by
  obtain ⟨B,d,k,p,_,one⟩ := Clock.cover e.region.reg Clock.launch.property Clock.finish.property
  have h : ContinuousOn (tested (k*f) (masked D ρ)) I :=
    tested_continuous d (subset_univ _) (e.region.global e.law).toBalance (p.regular.mul c)
      (fun t ht => tsupport_mul_subset_left.trans (p.inside _ ht))
      Clock.launch.property Clock.finish.property
  apply h.congr
  intro t ht
  rw [Cone.tested,mask_test e.region.reg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem e.region.reg.op.measurableSet] with x hx
  rw [Gross.Cone.slice,Pi.mul_apply,one t ht x hx,one_mul]

theorem Evolution.source (c : Continuous f) (ha : a ∈ I) (hb : b ∈ I) (l : a ≤ b) :
    IntervalIntegrable (value D f S) volume a b := by
  have r := e.region.rates e.law
  obtain ⟨B,k⟩ := (box_compact r.reg).exists_bound_of_continuousOn c.continuousOn
  have h : Integrable (fun z => f z * S z.1 z.2) (Clock.slab D a b) :=
    (r.integrable ha hb).bdd_mul c.aestronglyMeasurable (c:=B) ((slab_box r.reg ha hb).mono k)
  rw [intervalIntegrable_iff,uIoc_of_le l]
  exact h.integral_prod_left

theorem Evolution.weak (c : ContDiff ℝ ∞ g) (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (slope D g J) volume a b ∧
    value D (fixed g) ρ b - value D (fixed g) ρ a =
      (∫ t in a..b, value D (fixed g) S t) + ∫ t in a..b, slope D g J t := by
  obtain ⟨χ,h,_,one,k,_⟩ := e.region.reg.bd.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_univ (subset_univ _)
  have u (G : ℝ → Space → ℝ) (t) :
      testMass (χ*g) (masked D G) t = value D (fixed g) G t := by
    rw [mask_test e.region.reg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem e.region.reg.op.measurableSet] with x hx
    rw [Pi.mul_apply,(one x (subset_closure hx)).self_of_nhds,one_mul]
    rfl
  have v (t) (ht : t ∈ [[a,b]]) : testFlux (χ*g) J t = slope D g J t := by
    rw [slope,← integral_indicator e.region.reg.op.measurableSet]
    apply integral_congr_ae
    filter_upwards [e.region.off _ (uIcc_subset_Icc ha hb ht)] with x hx
    by_cases m : x ∈ D
    · have a : χ*g =ᶠ[𝓝 x] g := by
        filter_upwards [one x (subset_closure m)] with y hy
        rw [Pi.mul_apply,hy,one_mul]
      rw [indicator_of_mem m,a.fderiv_eq]
    rw [indicator_of_notMem m,hx (fun j => m (e.region.interior j)),map_zero]
  obtain ⟨i,q⟩ := (e.region.global e.law).weak (χ*g) (h.mul c) (k.mul_right) (subset_univ _)
  have l := i.mono_set ((uIcc_subset_Icc ha hb).trans Icc_subset_uIcc)
  have r := q _ ha _ hb
  rw [u,u,intervalIntegral.integral_congr (f:=testMass (χ*g) (masked D S))
    (fun _ _ => u _ _),intervalIntegral.integral_congr v] at r
  exact ⟨l.congr fun t ht => v t (uIoc_subset_uIcc ht),r⟩

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
