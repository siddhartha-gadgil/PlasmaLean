/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTangentialPair
public import PlasmaLean.Design.CircularMovingGraphWeakShape

/-! # Classical boundary currents for weak energy fields -/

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


open scoped RealInnerProductSpace

namespace GraphMetric
open AmbientShift

/-- A smooth surface current acts on ambient test fields without evaluating
the volume gradient on a set of measure zero. -/
structure BoundaryCurrent (m : ℕ) (i : CurvedFace) where
  J : Plane → Space
  smooth : ContDiff ℝ m J
  descends : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → J p = J q
  tangent : ∀ q, ⟪J q,i.N q⟫ = 0

variable {i j : CurvedFace} {U : Set Space} {m n s : ℕ} {v : gradientSpace U}
  {work : (Space → Space) → ℝ}

def BoundaryCurrent.pair (J : BoundaryCurrent m i) (A : Space → Space) :=
  ∫ q, ⟪A (i.toTestFace.map q),J.J q⟫ ∂cellMeasure

def BoundaryCurrent.Represents (J : BoundaryCurrent m i) (v : gradientSpace U) :=
  ∀ A : Space → Space, ContDiff ℝ ∞ A → ∃ L : gradientSpace U →L[ℝ] ℝ,
    L v = J.pair A ∧ ∀ u : potentials, L (testMap U u) =
      ∫ q, SmoothBoundary.flux i (fun x => cross (A x) (gradient u.val x)) q ∂cellMeasure

private def direction (i : CurvedFace) (e : Plane) (q : Plane) :=
  fderiv ℝ i.toTestFace.map q e

private theorem direction_period {p q : Plane} (h : i.toTestFace.map p = i.toTestFace.map q)
    (e : Plane) : direction i e p = direction i e q := by
  obtain ⟨a,b,rfl⟩ := i.emb.injective p q h
  have r (z) : i.toTestFace.map (z+(2*π*a,2*π*b)) = i.toTestFace.map z :=
    periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z a b
  rw [direction,direction,← fderiv_comp_add_right,funext r]

private theorem direction_smooth (i : CurvedFace) (e : Plane) :
    ContDiff ℝ ∞ (direction i e) := i.ak.fderiv.contDiff.clm_apply contDiff_const

private def weightTest (i : CurvedFace) (e : Plane) (A : Space → Space) (q : Plane) :=
  ⟪A (i.toTestFace.map q),direction i e q⟫

private theorem weight_smooth (i : CurvedFace) (e : Plane) {A : Space → Space}
    (ca : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (weightTest i e A) :=
  (ca.comp i.ak.contDiff).inner ℝ (direction_smooth i e)

private theorem weight_periodic (i : CurvedFace) (e : Plane) (A : Space → Space) :
    Periodic (weightTest i e A) := by
  have p (d : Plane) (h : ∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q) (q) :
      weightTest i e A (q+d) = weightTest i e A q := by
    rw [weightTest,weightTest,h,direction_period (h q)]
  constructor
  · intro a b
    simpa using p _ i.emb.periodicTorus.torusMap_add_θ (a,b)
  · intro a b
    simpa using p _ i.emb.periodicTorus.torusMap_add_φ (a,b)

private theorem coordinate_eval (i : CurvedFace) (e : Plane) (u : potentials) (q : Plane) :
    coordinate i e u q = ⟪gradient u.val (i.toTestFace.map q),direction i e q⟫ := by
  rw [coordinate,inner_gradient_left,fderiv_comp q ((test_regularity u).1.differentiable
    (by norm_num) _) (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak q trivial).differentiableAt)]
  rfl

private theorem coordinate_continuous (i : CurvedFace) (e : Plane) (u : potentials) :
    Continuous (coordinate i e u) :=
  (((test_regularity u).1.comp i.ak.contDiff).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

private theorem tangent_flux {σ : ℝ} (hσ : |σ| = 1)
    (ori : ∀ q, cross (direction i (1,0) q) (direction i (0,1) q) = (σ * i.area q) • i.N q)
    (u : potentials) (A : Space → Space) (q : Plane) :
    SmoothBoundary.flux i (fun x => cross (A x) (gradient u.val x)) q =
      σ * (weightTest i (1,0) A q * coordinate i (0,1) u q -
           weightTest i (0,1) A q * coordinate i (1,0) u q) := by
  have det (a b x y : Space) :
      ⟪cross a b,cross x y⟫ = ⟪a,x⟫ * ⟪b,y⟫ - ⟪a,y⟫ * ⟪b,x⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [SmoothBoundary.flux,coordinate_eval,coordinate_eval,weightTest,weightTest,← det,
    ori,real_inner_smul_right,← mul_assoc,← mul_assoc,← sq,← sq_abs,hσ]
  ring

private theorem make_current (i : CurvedFace) {f g : Label}
    (cf : ContDiff ℝ m f) (pf : Periodic f) (cg : ContDiff ℝ m g) (pg : Periodic g)
    (tf : TangentialTrace U (coordinate i (1,0))) (tg : TangentialTrace U (coordinate i (0,1)))
    (ef : ∀ k, realLoad f k = tf.coeff k v) (eg : ∀ k, realLoad g k = tg.coeff k v) :
    ∃ J : BoundaryCurrent m i, J.Represents v := by
  obtain ⟨σ,hσ,ori⟩ := i.flux_orientation
  let J := fun q => σ • (g q • direction i (1,0) q - f q • direction i (0,1) q)
  have c (e : Plane) : ContDiff ℝ m (direction i e) :=
    (direction_smooth i e).of_le (by simp)
  have cj : ContDiff ℝ m J := (contDiff_const (c := σ)).smul
    ((cg.smul (c (1,0))).sub (cf.smul (c (0,1))))
  have dj (p q) (h : i.toTestFace.map p = i.toTestFace.map q) : J p = J q := by
    simp only [J,direction_period h,i.descends pf.first pf.second p q h,
      i.descends pg.first pg.second p q h]
  have tj (q) : ⟪J q,i.N q⟫ = 0 := by
    simp [J,direction,real_inner_smul_left,inner_sub_left,i.normal]
  refine ⟨⟨J,cj,dj,tj⟩,?_⟩
  intro A ca
  obtain ⟨L,hl⟩ := tg.smooth_pair (weight_smooth i (1,0) ca) (weight_periodic i (1,0) A)
  obtain ⟨M,hm⟩ := tf.smooth_pair (weight_smooth i (0,1) ca) (weight_periodic i (0,1) A)
  have lin {x y : Label} (cx : Continuous x) (cy : Continuous y) :
      σ * ((∫ q, weightTest i (1,0) A q * y q ∂cellMeasure) -
        ∫ q, weightTest i (0,1) A q * x q ∂cellMeasure) =
      ∫ q, σ * (weightTest i (1,0) A q * y q - weightTest i (0,1) A q * x q) ∂cellMeasure := by
    erw [← integral_sub (cell_integrable ((weight_smooth i (1,0) ca).continuous.mul cy))
      (cell_integrable ((weight_smooth i (0,1) ca).continuous.mul cx)),integral_const_mul]
    rfl
  refine ⟨σ • (L-M),?_,?_⟩
  · simp only [smul_apply,sub_apply,smul_eq_mul,hl v g cg.continuous (fun k => (eg k).symm),
      hm v f cf.continuous (fun k => (ef k).symm)]
    rw [lin cf.continuous cg.continuous,BoundaryCurrent.pair]
    apply integral_congr_ae
    filter_upwards with q
    simp [J,weightTest,real_inner_smul_right,inner_sub_right,mul_comm]
  · intro u
    simp only [smul_apply,sub_apply,smul_eq_mul,
      hl _ _ (coordinate_continuous i (0,1) u) (fun k => tg.test k u),
      hm _ _ (coordinate_continuous i (1,0) u) (fun k => tf.test k u)]
    rw [lin (coordinate_continuous i (1,0) u) (coordinate_continuous i (0,1) u)]
    exact integral_congr_ae (Eventually.of_forall fun q => (tangent_flux hσ ori u A q).symm)

def Angular (n : ℕ) {U : Set Space} (v : gradientSpace U) : Prop :=
  ∀ P : AmbientShift, (∀ t, P.move t '' U = U) →
    ContDiff ℝ n (fun s => P.pullGradient U s v)

/-- Regular angular orbits yield a classical tangential boundary current. -/
theorem angular_current
    (r : ∀ P : AmbientShift, (∀ t, P.move t '' U = U) →
      ContDiff ℝ n (fun s => P.pullGradient U s v)) (hm : m+4 ≤ s) (hn : s+1 ≤ n)
    (weak : WeakCross i j U) (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (mu : MeasurableSet U) {P Q : AmbientShift}
    (inv : ∀ t, P.move t '' U = U) (inq : ∀ t, Q.move t '' U = U)
    (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1)) :
    ∃ J : BoundaryCurrent m i, J.Represents v := by
  have hs : 4 ≤ s := by omega
  obtain ⟨tf⟩ := coordinate_trace weak off (1,0)
  obtain ⟨tg⟩ := coordinate_trace weak off (0,1)
  obtain ⟨f,ef⟩ := tf.realize hs hn mu inv inq hp hq (r P inv).contDiffAt
    (r Q inq).contDiffAt
  obtain ⟨g,eg⟩ := tg.realize hs hn mu inv inq hp hq (r P inv).contDiffAt
    (r Q inq).contDiffAt
  exact make_current i (synthesis_smooth hm f) (synthesis_periodic f)
    (synthesis_smooth hm g) (synthesis_periodic g) tf tg ef eg

/-- Regular angular orbits yield a classical tangential boundary current. -/
theorem RegularField.current (r : RegularField n U work v) (hm : m+4 ≤ s) (hn : s+1 ≤ n)
    (weak : WeakCross i j U) (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (mu : MeasurableSet U) {P Q : AmbientShift}
    (inv : ∀ t, P.move t '' U = U) (inq : ∀ t, Q.move t '' U = U)
    (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1)) :
    ∃ J : BoundaryCurrent m i, J.Represents v := by
  exact angular_current r.angular
    hm hn weak off mu inv inq hp hq

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
