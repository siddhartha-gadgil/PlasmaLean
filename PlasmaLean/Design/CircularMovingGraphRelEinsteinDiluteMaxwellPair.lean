/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwellStatic

/-! # Adding a vacuum background to the local weak Maxwell evolution -/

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


namespace DiluteMaxwell

open Bath.Burn.Rel.Einstein Grey

open Fields.QSRank Discrepancy.Rays.Maxwell
open scoped Interval

open MaxwellGroup

variable {v d w g : ℝ → MaxwellGroup.State} {t : ℝ}

/-- The background only needs to annihilate the curls of the test
slices. It need not be globally curl-free away from the vessel. -/
theorem with_constant (a : Actual.Moving v d w) (u Y : MaxwellGroup.State)
    (i : IntervalIntegrable g volume 0 t)
    (z : ∀ s, (inner ℂ Y (w s)).re = 0) :
    (inner ℂ (forced u g t + Y) (v t)).re - (inner ℂ (u+Y) (v 0)).re =
      ∫ s in (0:ℝ)..t, (inner ℂ (forced u g s + Y) (d s - w s) + inner ℂ (g s) (v s)).re := by
  have cv : ContDiff ℝ 1 v := contDiff_one_iff_deriv.mpr
    ⟨fun s => (a.time s).differentiableAt,(funext (fun s => (a.time s).deriv)).symm ▸ a.cont⟩
  have c : ContDiff ℝ 1 (fun s => inner ℂ Y (v s)) := contDiff_const.inner ℂ cv
  have f : AbsolutelyContinuousOnInterval (fun s => (inner ℂ (forced u g s+Y) (v s)).re) 0 t := by
    simp only [inner_add_left]
    exact ((a.pairing_ac u i).add (c.contDiffOn.absolutelyContinuousOnInterval)).comp_of_contDiffAt
      (φ := Complex.reCLM) (fun _ _ => Complex.reCLM.contDiff.contDiffAt)
  have eq : (∫ s in (0:ℝ)..t, (inner ℂ (forced u g s + Y) (d s - w s) + inner ℂ (g s) (v s)).re) =
      (inner ℂ (forced u g t+Y) (v t)).re - (inner ℂ (forced u g 0+Y) (v 0)).re := by
    apply f.integral_eq_sub_of_ae_hasDerivAt
    filter_upwards [(back_int i).ae_hasDerivAt_integral] with s hs mem
    have y := ((hs (uIoc_subset_uIcc mem) 0 left_mem_uIcc).const_add u).inner ℂ
      (Actual.moving_derivative (a.time s) (a.graph s))
    simp only [inner_add_left,forced,MaxwellGroup.pairing]
    rw [(MaxwellGroup.free (-s)).inner_map_map] at y
    have j := y.add ((hasDerivAt_const s Y).inner ℂ (a.time s))
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s j
    simp only [inner_zero_left,add_zero,Complex.reCLM_apply,Complex.add_re,Function.comp_def,
      Pi.add_apply] at h
    rw [Complex.add_re,Complex.add_re,inner_sub_right,Complex.sub_re,z,sub_zero]
    convert h using 1
    · rfl
    exact add_right_comm _ _ _
  rw [MaxwellGroup.initial] at eq
  exact eq.symm

theorem signed_constant {P : Actual.Put} {X Y : Actual.Reader}
    (h : Actual.Signed P X Y) (pt : 0 ≤ t) (u B : MaxwellGroup.State)
    (i : IntegrableOn g (Ioc 0 t)) {A : ℝ × Space → Space}
    (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (z : ∀ s, (∫ y, ⟪Y (B y),fieldCurl (fun x => A (s,x)) y⟫) = 0) :
    (∫ x, ⟪X ((forced u g t + B : MaxwellGroup.State) x),A (t,x)⟫) -
      (∫ x, ⟪X ((u+B : MaxwellGroup.State) x),A (0,x)⟫) =
      ∫ s in Ioc 0 t, ∫ x, Actual.action A s x (X ((forced u g s+B : MaxwellGroup.State) x))
        (Y ((forced u g s+B : MaxwellGroup.State) x)) (-X (g s x)) := by
  obtain ⟨v,d,w,a,b,f,l⟩ := Actual.moving (P.contDiff.comp c) (k.comp_left (map_zero P))
  have j (s) : (inner ℂ B (w s)).re = 0 := by
    rw [Actual.real_pair B l s]
    have q (y) : (inner ℂ (B y) (Actual.rot (P ∘ A) (s,y))).re =
        -⟪Y (B y),fieldCurl (fun x => A (s,x)) y⟫ :=
      h.curl _ (fun x => A (s,x)) _ ((c.comp₂ (contDiff_const (c:=s)) contDiff_id).differentiable
        one_ne_zero y)
    simp_rw [q,integral_neg,z,neg_zero]
  have m := with_constant a u B ((intervalIntegrable_iff_integrableOn_Ioc_of_le pt).mpr i) j
  rw [intervalIntegral.integral_of_le pt,Actual.real_pair _ b,Actual.real_pair _ b] at m
  simp only [Function.comp_apply,h.read] at m
  refine m.trans (integral_congr_ae ?_)
  filter_upwards with s
  rw [Actual.point_pair _ _ b f l]
  simp only [h.point_eq c]

end DiluteMaxwell
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
