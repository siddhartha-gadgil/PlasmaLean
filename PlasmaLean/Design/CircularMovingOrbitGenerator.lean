/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitWindow

/-! # Banach presentations of the closed generators of angular translations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff


open scoped ShapeCoefficient


open AmbientShift


namespace AmbientShift

variable {U K : Set Space} (P : AmbientShift) (mu : MeasurableSet U)
  (inv : ∀ t, P.move t '' U = U)

include mu inv

/-- The derivative of an orbit satisfies the same transport law. -/
theorem generator_at {v w : gradientSpace U}
    (d : HasDerivAt (fun t => P.pullGradient U t v) w 0) (t : ℝ) :
    HasDerivAt (fun s => P.pullGradient U s v) (P.pullGradient U t w) t := by
  have a := (P.pullGradient U t).hasFDerivAt.comp_hasDerivAt 0 d
  have b : HasDerivAt (fun s => P.pullGradient U t (P.pullGradient U (s-t) v))
      (P.pullGradient U t w) t := by
    simpa [Function.comp_def] using
      (show HasDerivAt (fun s => P.pullGradient U t (P.pullGradient U s v))
          (P.pullGradient U t w) (t-t) by rw [sub_self]; exact a).scomp (h := fun z => z-t) t
          ((hasDerivAt_id' t).sub_const t)
  simpa only [← P.pullGradient_add mu inv,sub_add_cancel] using b

/-- The graph of a shift generator is closed in the energy norm. -/
theorem generator_closed :
    IsClosed {p : gradientSpace U × gradientSpace U |
      HasDerivAt (fun t => P.pullGradient U t p.1) p.2 0} := by
  apply IsSeqClosed.isClosed
  intro v y hv hy
  have b' : Continuous (fun t : ℝ => P.metricOperator U (-t)) :=
    (P.metricOperator_smooth U).continuous.comp continuous_neg
  obtain ⟨C,c⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).exists_bound_of_continuousOn
    (f := fun t => P.metricOperator U (-t)) b'.continuousOn
  have u : TendstoUniformlyOn (fun j t => P.pullGradient U t (v j).2)
      (fun t => P.pullGradient U t y.2) atTop (Ioo (-1:ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε p
    have r : Tendsto (fun j => √C * ‖y.2 - (v j).2‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := y.2)).sub (continuous_snd.tendsto y |>.comp hy)).norm.const_mul (√C)
    filter_upwards [r.eventually (gt_mem_nhds p)] with j hj t ht
    rw [dist_eq_norm,← map_sub]
    exact (pull_norm P mu inv t _).trans_lt
      ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c t (Ioo_subset_Icc_self ht))) (norm_nonneg _)).trans_lt hj)
  have g := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo u
    (f := fun j t => P.pullGradient U t (v j).1) (g := fun t => P.pullGradient U t y.1)
    (.of_forall fun j t _ => P.generator_at mu inv (hv j) t)
    (fun t _ => ((P.pullGradient U t).continuous.tendsto _).comp (continuous_fst.tendsto y |>.comp hy))
    (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by constructor <;> norm_num)
  rw [P.pullGradient_zero mu inv] at g
  exact g

/-- Angular differentiability with the derivative in a specified regularity
class is again a Banach domain. -/
theorem generator_presented {R : gradientSpace U → Prop} (h : Presented R) :
    Presented (fun v : gradientSpace U => ∃ w, R w ∧
      HasDerivAt (fun t => P.pullGradient U t v) w 0) := by
  let V : Submodule ℝ (gradientSpace U × gradientSpace U) := {
    carrier := {p | HasDerivAt (fun t => P.pullGradient U t p.1) p.2 0}
    zero_mem' := by simpa using hasDerivAt_const (0:ℝ) (0 : gradientSpace U)
    add_mem' := by
      intro x y hx hy
      change HasDerivAt _ _ _ at hx hy
      simp only [Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,map_add]
      exact hx.add hy
    smul_mem' := by
      intro a x hx
      change HasDerivAt _ _ _ at hx
      simp only [Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,map_smul]
      exact hx.const_smul a }
  let A := ContinuousLinearMap.fst ℝ (gradientSpace U) (gradientSpace U)
  let B := ContinuousLinearMap.snd ℝ (gradientSpace U) (gradientSpace U)
  have s := ((h.preimage B).inter (Presented.closed V (P.generator_closed mu inv))).image A
  have e : (fun x => ∃ p, (R (B p) ∧ p ∈ V) ∧ A p = x) =
      (fun v : gradientSpace U => ∃ w, R w ∧ HasDerivAt (fun t => P.pullGradient U t v) w 0) := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨u,w⟩,h,rfl⟩
      exact ⟨w,h⟩
    · rintro ⟨w,h⟩
      exact ⟨(x,w),h,rfl⟩
  rwa [← e]

omit mu inv in
/-- Mixed derivatives along two generators, together with Cartesian control
on the fixed window up to the smaller of two and the remaining order. -/
def WindowWords (Q : AmbientShift) (K : Set Space) : ℕ → gradientSpace U → Prop
  | 0, _ => True
  | n+1, v => WindowWords Q K n v ∧ VectorH (U ∩ K) (min 2 (n+1)) v ∧
    (∃ w, WindowWords Q K n w ∧ HasDerivAt (fun t => P.pullGradient U t v) w 0) ∧
    (∃ w, WindowWords Q K n w ∧ HasDerivAt (fun t => Q.pullGradient U t v) w 0)

variable (Q : AmbientShift) (inq : ∀ t, Q.move t '' U = U)
include inq

theorem words_presented (cp : IsCompact K) (n : ℕ) :
    Presented (fun v : gradientSpace U => WindowWords P Q K n v) := by
  induction n with
  | zero => exact Presented.full
  | succ n ih =>
    exact ih.inter ((vector_window_presented inter_subset_right cp inter_subset_left _).inter
      ((P.generator_presented mu inv ih).inter (Q.generator_presented mu inq ih)))

/-- Add the two high angular conditions to the finite collection of local
Cartesian and angular derivative conditions. -/
def RegularOrbit (K : Set Space) (v : gradientSpace U) :=
  WindowWords P Q K 6 v ∧ HalfOrbit 18 (fun t => P.pullGradient U t v) ∧
    HalfOrbit 18 (fun t => Q.pullGradient U t v)

theorem regular_presented (cp : IsCompact K) :
    Presented (fun v : gradientSpace U => RegularOrbit P Q K v) :=
  (P.words_presented mu inv Q inq cp 6).inter
    ((Presented.half_domain (P.pullGradient U) 18).inter
      (Presented.half_domain (Q.pullGradient U) 18))
