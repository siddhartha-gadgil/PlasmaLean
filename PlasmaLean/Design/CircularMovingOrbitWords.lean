/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitGenerator

/-! # Multipliers acting on angular words and Cartesian windows -/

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


open GraphMetric
open scoped ShapeCoefficient

variable {P Q : AmbientShift} {U K : Set Space} {v w : gradientSpace U} {n : ℕ}
    {A : ShapeCoefficient}

/-- The constant identity multiplier on the entire ambient space. -/
def unitMatrix : ShapeCoefficient := BoundedContinuousFunction.const _
  (ContinuousLinearMap.id ℝ Space)

theorem unitMatrix_data (m : ℕ) : MatrixData m unitMatrix :=
  ⟨contDiff_const,∅,isCompact_empty,_,fun _ _ => rfl⟩

theorem matrix_unit (U : Set Space) : matrix U unitMatrix =
    ContinuousLinearMap.id ℝ (gradientSpace U) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  change ⟪(gradientSpace U).orthogonalProjectionOnto (multiplier U unitMatrix v.val),w⟫ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ⟪multiplier U unitMatrix v.val,w.val⟫ = ⟪v.val,w.val⟫
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_apply unitMatrix v.val] with x hx
  rw [hx]
  rfl

private theorem implicit_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E} {u f : ℝ → E} {v : E}
    (d : HasDerivAt A B 0) (e : A 0 = ContinuousLinearMap.id ℝ E)
    (h : HasDerivAt f v 0) (eq : ∀ t, A t (u t) = f t) :
    HasDerivAt u (v - B (u 0)) 0 := by
  have iz : (A 0).IsInvertible := by
    rw [e]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have du : DifferentiableAt ℝ u 0 := by
    have di := (iz.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero
    have a : DifferentiableAt ℝ (fun t => (A t).inverse) 0 :=
      di.comp (f := A) 0 d.differentiableAt
    apply (a.clm_apply h.differentiableAt).congr_of_eventuallyEq
    filter_upwards [d.continuousAt.eventually iz.eventually_nhds] with t it
    exact it.injective ((eq t).trans (it.self_apply_inverse _).symm)
  have z := d.clm_apply du.hasDerivAt
  rw [show (fun t => A t (u t)) = f from funext eq,e,ContinuousLinearMap.id_apply,
    add_comm] at z
  rw [← eq_sub_of_add_eq (z.unique h)]
  exact du.hasDerivAt

private theorem explicit_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {B C : E →L[ℝ] E} {u f : ℝ → E} {v w : E}
    (d : HasDerivAt A B 0) (h : HasDerivAt u v 0)
    (e : A 0 = C) (z : u 0 = w) (eq : ∀ t, A t (u t) = f t) :
    HasDerivAt f (C v + B w) 0 := by
  have g := d.clm_apply h
  rw [show (fun t => A t (u t)) = f from funext eq,e,z,add_comm] at g
  exact g

variable (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
include mu inv

set_option maxHeartbeats 650000 in
theorem matrix_generator (c : MatrixData (n+1) A)
    (h : HasDerivAt (fun t => P.pullGradient U t v) w 0) :
    ∃ B C : ShapeCoefficient, MatrixData n B ∧ MatrixData n C ∧
      HasDerivAt (fun t => P.pullGradient U t (matrix U A v))
        (matrix U A w + matrix U B v - matrix U C (matrix U A v)) 0 := by
  obtain ⟨B,cb,db⟩ := c.operator_rate mu inv
  obtain ⟨C,cc,dc⟩ := (unitMatrix_data (n+1)).operator_rate mu inv
  refine ⟨B,C,cb,cc,?_⟩
  have g := explicit_rate db h (P.translatedOperator_zero mu inv _)
    (show P.pullGradient U 0 v = v by rw [P.pullGradient_zero mu inv]; rfl)
    (P.translated_equation mu inv (A := matrix U A) (v := v) rfl)
  have z := implicit_rate dc
    ((P.translatedOperator_zero mu inv _).trans (matrix_unit U)) g
    (u := fun t => P.pullGradient U t (matrix U A v))
    (P.translated_equation mu inv (A := matrix U unitMatrix) (v := matrix U A v) (by rw [matrix_unit]; rfl))
  rw [P.pullGradient_zero mu inv] at z
  exact z

variable (cp : IsCompact K) (inq : ∀ t, Q.move t '' U = U)
include cp inq

omit mu inv cp inq in
private theorem combine_domain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → Prop} (h : Presented S) {x y z : E} (a : S x) (b : S y) (d : S z) :
    S (x+y-z) := by
  obtain ⟨Y,_,_,_,J,_,e⟩ := h
  obtain ⟨x,rfl⟩ := (e _).mp a
  obtain ⟨y,rfl⟩ := (e _).mp b
  obtain ⟨z,rfl⟩ := (e _).mp d
  exact (e _).mpr ⟨x+y-z,by rw [map_sub,map_add]⟩

theorem WindowWords.combine {u : gradientSpace U}
    (a : WindowWords P Q K n v) (b : WindowWords P Q K n w)
    (d : WindowWords P Q K n u) : WindowWords P Q K n (v+w-u) := by
  exact combine_domain (P.words_presented mu inv Q inq cp n) a b d

omit mu inv cp inq in
theorem WindowWords.vector (a : WindowWords P Q K n v) :
    VectorH (U ∩ K) (min 2 n) v := by
  cases n with
  | zero => exact vectorH_zero _ _
  | succ n => exact a.2.1

variable (nz : ∀ x ∈ K, P.angularNormal Q x ≠ 0)
include nz

/-- Projection of a matrix product preserves all low angular words and their
local Cartesian estimates. No commutation of the generators is needed. -/
theorem WindowWords.matrix_mul (a : WindowWords P Q K n v) (c : MatrixData (n+1) A) :
    WindowWords P Q K n (matrix U A v) := by
  induction n generalizing A v with
  | zero => trivial
  | succ n ih =>
    have b : WindowWords P Q K n (matrix U A v) := ih a.1 (c.lower (by omega))
    have d {R : AmbientShift} (s : ∀ t, R.move t '' U = U)
        (h : ∃ w, WindowWords P Q K n w ∧ HasDerivAt (fun t => R.pullGradient U t v) w 0) :
        ∃ w, WindowWords P Q K n w ∧
          HasDerivAt (fun t => R.pullGradient U t (matrix U A v)) w 0 := by
      obtain ⟨w,r,dw⟩ := h
      obtain ⟨B,C,cb,cc,z⟩ := matrix_generator mu s c dw
      exact ⟨_,WindowWords.combine mu inv cp inq (ih r (c.lower (by omega)))
        (ih a.1 cb) (ih b cc),z⟩
    obtain ⟨y,hy,dy⟩ := d inv a.2.2.1
    obtain ⟨z,hz,dz⟩ := d inq a.2.2.2
    refine ⟨b,?_,⟨y,hy,dy⟩,⟨z,hz,dz⟩⟩
    have ne (x) (hx : x ∈ K) :
        ⟪P.angularNormal Q x,unitMatrix x (P.angularNormal Q x)⟫ ≠ 0 :=
      (real_inner_self_pos.mpr (nz x hx)).ne'
    cases n with
    | zero =>
      have f : DivRep (U ∩ K) 0 (matrix U unitMatrix (matrix U A v)) := by
        rw [matrix_unit,ContinuousLinearMap.id_apply]
        exact DivRep.matrix_field mu inter_subset_left (by norm_num; exact c.smooth) a.vector
      exact conormal_succ mu cp inv inq ne contDiff_const f dy dz b.vector hy.vector hz.vector
    | succ n =>
      have f : DivRep (U ∩ K) 1 (matrix U unitMatrix (matrix U A v)) := by
        rw [matrix_unit,ContinuousLinearMap.id_apply]
        have x := a.vector
        rw [min_eq_left (by omega)] at x
        exact DivRep.matrix_field mu inter_subset_left
          (c.smooth.of_le (by exact_mod_cast (show 1+1+1 ≤ n+1+1+1 by omega))) x
      have one {u : gradientSpace U} (h : WindowWords P Q K (n+1) u) :
          VectorH (U ∩ K) 1 u := by
        have r := h.vector
        cases n with
        | zero => exact r
        | succ n =>
          rw [min_eq_left (by omega)] at r
          exact fun _ => (r _).1
      have e := conormal_succ mu cp inv inq ne contDiff_const f dy dz
        (one b) (one hy) (one hz)
      rw [min_eq_left (by omega)]
      exact e

/-- Compact regular sources produce the same finite angular domain by the
Cartesian conormal recursion for the identity metric. -/
theorem WindowWords.of_cascade (h : Cascade unitMatrix (n+1) v) : WindowWords P Q K n v := by
  have ne (x) (hx : x ∈ K) :
      ⟪P.angularNormal Q x,unitMatrix x (P.angularNormal Q x)⟫ ≠ 0 :=
    (real_inner_self_pos.mpr (nz x hx)).ne'
  have i : (matrix U unitMatrix).IsInvertible := by
    rw [matrix_unit]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  induction n generalizing v with
  | zero => trivial
  | succ n ih =>
    have z : Cascade unitMatrix (n+1+1) (matrix U unitMatrix v) := by
      rw [matrix_unit]; exact h
    have d {R : AmbientShift} (s : ∀ t, R.move t '' U = U) :
        ∃ w, WindowWords P Q K n w ∧ HasDerivAt (fun t => R.pullGradient U t v) w 0 := by
      refine ⟨R.orbitJet v,ih ?_,z.rate mu s (unitMatrix_data _) i⟩
      simpa only [matrix_unit,ContinuousLinearMap.id_apply] using
        z.jet mu s (unitMatrix_data _) i
    refine ⟨ih (h.lower (by omega)),?_,d inv,d inq⟩
    cases n with
    | zero => exact z.one mu cp inv inq ne i (unitMatrix_data _)
    | succ n =>
      rw [min_eq_left (by omega)]
      exact (z.lower (by omega : 3 ≤ n+1+1+1)).two mu cp inv inq ne i (unitMatrix_data _)
