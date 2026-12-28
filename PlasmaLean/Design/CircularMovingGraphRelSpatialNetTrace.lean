/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionTest
public import PlasmaLean.Design.CircularMovingGraphRelSpatialQuietTrace

/-! # Signed transport through arbitrary cuts with a localized flux -/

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

namespace Net

variable {D W G U : Set Space} {M Y a b : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ} {p : PulseRate 10}

/-- Time-integrated pairing at any two endpoints. Only the density and
source bounds enter, independently of the gradients of the probe. -/
theorem probe (mw : MeasurableSet W) (h : Balance W 10 M ρ S J)
    (density : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict W, ‖ρ t x‖ ≤ Y)
    (source : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict W, ‖S t x‖ ≤ Y)
    (py : 0 ≤ Y) (ha : a ∈ I) (hb : b ∈ I)
    (c : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) (s : tsupport g ⊆ W)
    (pos : ∀ x, 0 ≤ g x) :
    |∫ t in a..b, testFlux g J t| ≤ 12 * ((∫ x, g x) * Y) := by
  have i := c.continuous.integrable_of_hasCompactSupport (μ:=volume) kg
  have e := (h.weak g c kg s).2 a ha b hb
  have u := abs_le.mp (StressObstruction.mass_bound mw i pos s (density b hb))
  have v := abs_le.mp (StressObstruction.mass_bound mw i pos s (density a ha))
  have d : |b-a| ≤ 10 := by
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  have z : ‖∫ t in a..b, testMass g S t‖ ≤ (∫ x, g x) * Y * 10 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left d (mul_nonneg (integral_nonneg pos) py))
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Real.norm_eq_abs]
    exact StressObstruction.mass_bound mw i pos s
      (source t (uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht)))
  rw [Real.norm_eq_abs,abs_le] at z
  rw [abs_le]
  constructor <;> linarith only [e,u.1,u.2,v.1,v.2,z.1,z.2]

/-- A compact flux support can be cut out of every interior probe.
Once a sharp trace exists, the bound is independent of the perimeter. -/
theorem interval (mw : MeasurableSet W) (h : Balance W 10 M ρ S J)
    (density : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict W, ‖ρ t x‖ ≤ Y)
    (source : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict W, ‖S t x‖ ≤ Y)
    (py : 0 ≤ Y) (compact : IsCompact G) (op : IsOpen U) (sub : G ⊆ U)
    (finite : volume U ≠ ⊤)
    (off : ∀ t ∈ I, ∀ᵐ x ∂volume, x ∉ G → J t x = 0)
    (dw : D ⊆ W) (tr : Trace D J p) (ha : a ∈ I) (hb : b ∈ I) :
    |∫ t in a..b, p.rate t| ≤ 12 * (volume.real U * Y) := by
  obtain ⟨f,cf,rf,one,kf,sf⟩ := compact.exists_contDiff_cutoff_eventuallyEq_one op sub
  by_contra! lt
  obtain ⟨g,cg,_,sg,vg,_,_,e⟩ := tr _ (sub_pos.mpr lt)
  let q (x : Space) := f x * g x
  have z (x) : q x ∈ Icc (0:ℝ) 1 := by
    have r : f x ∈ Icc (0:ℝ) 1 := rf (mem_range_self _)
    exact ⟨mul_nonneg r.1 (vg x).1,(mul_le_of_le_one_right r.1 (vg x).2).trans r.2⟩
  have c : ContDiff ℝ ∞ q := cf.mul cg
  have k : HasCompactSupport q := kf.mul_right
  have j : (∫ x, q x) ≤ volume.real U := by
    have i := c.continuous.integrable_of_hasCompactSupport (μ:=volume) k
    have eq : (∫ x in U, q x) = ∫ x, q x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [show q x = f x * g x from rfl,image_eq_zero_of_notMem_tsupport (mt (@sf x) hx),zero_mul]
    rw [← eq]
    simpa using (setIntegral_mono i.integrableOn (integrableOn_const (C:=(1:ℝ)) finite)
      (fun x => (z x).2))
  have bnd := (probe mw h density source py ha hb c k
    (tsupport_mul_subset_right.trans (sg.trans dw)) (fun x => (z x).1)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right j py) (by norm_num))
  have eq : (∫ t in a..b, testFlux q J t) = ∫ t in a..b, testFlux g J t := by
    apply intervalIntegral.integral_congr
    intro t ht
    apply integral_congr_ae
    filter_upwards [off t (uIcc_subset_Icc ha hb ht)] with x hx
    by_cases it : x ∈ G
    · have j : q =ᶠ[𝓝 x] g := by
        filter_upwards [one x it] with y hy
        simp [q,hy]
      rw [j.fderiv_eq]
    rw [hx it,map_zero,map_zero]
  rw [eq,abs_le] at bnd
  obtain ⟨l,r⟩ := abs_lt.mp (e a ha b hb)
  rcases lt_or_ge (∫ t in a..b, p.rate t) 0 with m|m
  · rw [abs_of_neg m] at l
    linarith only [l,bnd.2]
  rw [abs_of_nonneg m] at r
  linarith only [r,bnd.1]

end Net

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
