/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAtomLoads
public import PlasmaLean.Design.CircularMovingOrbitEstimate

/-! # Representing the three magnetic interactions on fixed spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Frequency


open scoped RealInnerProductSpace
open AmbientShift

variable {U : Set Space} {P : AmbientShift}

theorem metric_near (P : AmbientShift) (U : Set Space) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (P.metricOperator U t).IsInvertible :=
  (P.metricOperator_smooth U).continuous.continuousAt.eventually
    (P.metricOperator_invertible U).eventually_nhds

private theorem metric_reduce {t : ℝ} (h : (P.metricOperator U t).IsInvertible)
    {a b x y : gradientSpace U} (ha : P.metricOperator U t a = x)
    (hb : P.metricOperator U t b = y) :
    ⟪P.metricOperator U t a,b⟫ = ⟪x,(P.metricOperator U t).inverse y⟫ := by
  rw [ha,h.inverse_apply_eq.mpr hb.symm]

theorem atomHeight_periodic (s : ℕ) (side : Bool) (k : Bool × FaceMode) :
    Periodic (atomHeight s side k) := synthesis_periodic _

private theorem force_xi (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (s : ℕ) (e : Plane)
    (a : ∀ (k : Bool × FaceMode) (t : ℝ), ShapeDerivative i o
      (fun q => atomHeight s false k (q-t • e)) (fun q => atomHeight s true k (q-t • e)))
    (off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map))
    (hi : P.Translates i e) :
    ∃ L : Bool × FaceMode → ℝ → gradientSpace (core i.R i.z), JetBound atomWeight L ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ k, P.metricOperator (core i.R i.z) t ((a k t).pulledInner P t ci) = L k t := by
  obtain ⟨wi,wo⟩ := weak_cross_shell i o oi oo axis ci co nest
  obtain ⟨X,hX,x⟩ := atom_loads hi.regular_X (weak_cross_core i o oi axis ci) off s false
  have pi := atomHeight_periodic s false
  refine ⟨_,hX,?_⟩
  intro t ht k

  apply test_ext
  intro u
  rw [x k t ht u]
  exact (a k t).pulled_inner_test hi (pi k) oi axis ci
    (test_regularity u).1 (test_regularity u).2

private theorem force_yi (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (s : ℕ) (e : Plane)
    (a : ∀ (k : Bool × FaceMode) (t : ℝ), ShapeDerivative i o
      (fun q => atomHeight s false k (q-t • e)) (fun q => atomHeight s true k (q-t • e)))
    (off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map))
    (hi : P.Translates i e) (ho : P.Translates o e) :
    ∃ L : Bool × FaceMode → ℝ → gradientSpace (core o.R o.z \ core i.R i.z), JetBound atomWeight L ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ k, P.metricOperator (core o.R o.z \ core i.R i.z) t ((a k t).pulledShell P t co) = L k t := by
  obtain ⟨wi,wo⟩ := weak_cross_shell i o oi oo axis ci co nest
  obtain ⟨Y,hY,y⟩ := atom_loads hi.regular_Y wi off s false
  obtain ⟨Z,hZ,z⟩ := atom_loads ho.regular_X wo off.symm s true
  have pi := atomHeight_periodic s false
  have po := atomHeight_periodic s true
  refine ⟨_,hZ.sub hY,?_⟩
  intro t ht k

  apply test_ext
  intro u
  rw [inner_sub_left,z k t ht u,y k t ht u]
  exact (a k t).pulled_shell_test hi ho (pi k) (po k) oi oo axis ci co nest
    (test_regularity u).1 (test_regularity u).2

private theorem force_zi (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (s : ℕ) (e : Plane)
    (a : ∀ (k : Bool × FaceMode) (t : ℝ), ShapeDerivative i o
      (fun q => atomHeight s false k (q-t • e)) (fun q => atomHeight s true k (q-t • e)))
    (off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map))
    (ho : P.Translates o e) :
    ∃ L : Bool × FaceMode → ℝ → gradientSpace ((core o.R o.z)ᶜ), JetBound atomWeight L ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ k, P.metricOperator ((core o.R o.z)ᶜ) t ((a k t).pulledOutside P t) = L k t := by
  have ax := nest (subset_closure axis)
  obtain ⟨wi,wo⟩ := weak_cross_shell i o oi oo axis ci co nest
  obtain ⟨W,hW,w⟩ := atom_loads ho.regular_Y (weak_cross_exterior o i oo ax co) off.symm s true
  have po := atomHeight_periodic s true
  refine ⟨_,hW.neg,?_⟩
  intro t ht k

  apply test_ext
  intro u
  rw [inner_neg_left,w k t ht u]
  exact (a k t).pulled_outside_test ho (po k) oo ax co
    (test_regularity u).1 (test_regularity u).2


private theorem response_estimate (P : AmbientShift) (U : Set Space)
    (v : Bool × FaceMode → ℝ → gradientSpace U)
    (rep : ∃ L : Bool × FaceMode → ℝ → gradientSpace U, JetBound atomWeight L ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ k, P.metricOperator U t (v k t) = L k t) :
    OrbitEstimate (fun k l t => ⟪P.metricOperator U t (v k t),v l t⟫) := by
  obtain ⟨L,h,eq⟩ := rep
  apply (metric_estimate P U h).congr
  intro k l
  filter_upwards [metric_near P U,Ioo_mem_nhds (by norm_num : (-1:ℝ)<0)
    (by norm_num : (0:ℝ)<1)] with t ht it
  exact (metric_reduce ht (eq t it k) (eq t it l)).symm

/-- A single ambient action transports both faces. The shell load uses their difference. -/
theorem magnetic_estimate (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (s : ℕ) (e : Plane)
    (a : ∀ (k : Bool × FaceMode) (t : ℝ), ShapeDerivative i o
      (fun q => atomHeight s false k (q-t • e)) (fun q => atomHeight s true k (q-t • e))) :
    OrbitEstimate (fun k l t => (a k t).magnetic (a l t)) := by
  have off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map) := by
    have ri : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact subset_union_right
    exact Set.disjoint_left.mpr fun _ ho hi => pathComponentIn_subset (nest (ri hi)) ho
  obtain ⟨P,hi,ho⟩ := i.shift_pair o off.symm e e
  have x := response_estimate P (core i.R i.z) (fun k t => (a k t).pulledInner P t ci)
    (force_xi i o oi oo axis ci co nest s e a off hi)
  have y := response_estimate P (core o.R o.z \ core i.R i.z)
    (fun k t => (a k t).pulledShell P t co) (force_yi i o oi oo axis ci co nest s e a off hi ho)
  have z := response_estimate P (core o.R o.z)ᶜ (fun k t => (a k t).pulledOutside P t)
    (force_zi i o oi oo axis ci co nest s e a off ho)
  exact ((x.add y).add z).congr fun k l => Eventually.of_forall fun t =>
    ((a k t).pulled_magnetic (a l t) hi ho t ci co).symm

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
