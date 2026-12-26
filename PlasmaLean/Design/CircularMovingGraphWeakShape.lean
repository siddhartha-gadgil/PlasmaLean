/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCurlLift
public import PlasmaLean.Design.CircularMovingGraphNormalCartesian

/-! # Weak harmonic shape fields and their first Cartesian derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

variable {n : ℕ} {work : (Space → Space) → ℝ}

def NearH1 (U : Set Space) (v : gradientSpace U) (i : CurvedFace) :=
  ∃ K : Set Space, IsCompact K ∧ range i.toTestFace.map ⊆ interior K ∧
    ∀ e T : Space, EnergyDerivative (U ∩ K) (fun x => ⟪e,v.val x⟫) T

theorem CurlDatum.collar (h : CurlDatum n U work) (hn : 1 ≤ n) (mu : MeasurableSet U)
    {v : gradientSpace U} (d : WeakDatum U work v) {P Q : AmbientShift} {i : CurvedFace}
    (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1))
    (inv : ∀ s, P.move s '' U = U) (inq : ∀ s, Q.move s '' U = U) :
    NearH1 U v i := by
  let D : ℝ →ₗ[ℝ] (Space → Space) := 0
  obtain ⟨K,ck,inc,b⟩ := frame_near D isCompact_empty (by simp [D,contDiff_const])
    (by simp [D]) hp hq
  have nx := b.self_of_nhds
  simp only [metric_zero] at nx
  have cn : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have w := ((h.angular mu d P inv).differentiable (ne_of_gt (zero_lt_one.trans_le cn)) 0).hasDerivAt
  have z := ((h.angular mu d Q inq).differentiable (ne_of_gt (zero_lt_one.trans_le cn)) 0).hasDerivAt
  have div := h.solenoidal hn d
  refine ⟨K,ck,inc,?_⟩
  intro e T
  exact invert_conormal P Q mu ck contDiff_const (fun x hx => (nx x hx).ne')
    (P.contraction_derivative mu inv w T) (Q.contraction_derivative mu inq z T)
    (P.conormal_derivative Q mu inv inq contDiff_const continuous_const div w z T) e

structure RegularField (n : ℕ) (U : Set Space) (work : (Space → Space) → ℝ)
    (v : gradientSpace U) : Prop where
  datum : WeakDatum U work v
  div : WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) v
  angular : ∀ P : AmbientShift, (∀ t, P.move t '' U = U) →
    ContDiff ℝ n (fun s => P.pullGradient U s v)

theorem CurlDatum.regular (h : CurlDatum n U work) (hn : 1 ≤ n) (mu : MeasurableSet U)
    {v : gradientSpace U} (d : WeakDatum U work v) : RegularField n U work v :=
  ⟨d,h.solenoidal hn d,h.angular mu d⟩

structure WeakShape (n : ℕ) (i o : CurvedFace) (h k : Plane → ℝ) where
  innerSide : gradientSpace (core i.R i.z)
  shell : gradientSpace (core o.R o.z \ core i.R i.z)
  outside : gradientSpace (core o.R o.z)ᶜ
  innerData : RegularField n _ (shapeWork i i.X h) innerSide
  shellData : RegularField n _ (fun Y => shapeWork o o.X k Y - shapeWork i i.Y h Y) shell
  outerData : RegularField n _ (fun Y => -shapeWork o o.Y k Y) outside
  innerH1 : NearH1 _ innerSide i
  firstH1 : NearH1 _ shell i
  secondH1 : NearH1 _ shell o
  outerH1 : NearH1 _ outside o

open ShapeDerivative

theorem weak_shape (i o : CurvedFace) (hn : 1 ≤ n)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {h k : Plane → ℝ} (ch : ContDiff ℝ (n+1) h) (ph : Periodic h)
    (ck : ContDiff ℝ (n+1) k) (pk : Periodic k) : Nonempty (WeakShape n i o h k) := by
  obtain ⟨a,b,c⟩ := curl_data i o hn oi oo axis ci co nest ch ph ck pk
  obtain ⟨x,dx,_⟩ := a.solve hn
  obtain ⟨y,dy,_⟩ := b.solve hn
  obtain ⟨z,dz,_⟩ := c.solve hn
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    apply disjoint_left.mpr
    intro p hp
    have m : p ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr hp
    exact pathComponentIn_subset (nest m)
  obtain ⟨P,p,r⟩ := i.shift_pair o sep (1,0) (1,0)
  obtain ⟨Q,q,s⟩ := i.shift_pair o sep (0,1) (0,1)
  have mi := core_measurable i
  have mm := shell_measurable i o
  have mo := (core_measurable o).compl
  exact ⟨⟨x,y,z,a.regular hn mi dx,b.regular hn mm dy,c.regular hn mo dz,
    a.collar hn mi dx p q p.core_image q.core_image,
    b.collar hn mm dy p q (p.shell_image r) (q.shell_image s),
    b.collar hn mm dy r s (p.shell_image r) (q.shell_image s),
    c.collar hn mo dz r s r.exterior_image s.exterior_image⟩⟩

namespace WeakShape
variable {i o : CurvedFace} {h k : Plane → ℝ}

instance : Subsingleton (WeakShape n i o h k) where
  allEq a b := by
    have x := a.innerData.datum.unique b.innerData.datum
    have y := a.shellData.datum.unique b.shellData.datum
    have z := a.outerData.datum.unique b.outerData.datum
    cases a
    cases b
    cases x
    cases y
    cases z
    rfl

def classical (v : WeakShape n i o h k)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ch : ContDiff ℝ 2 h) (ph : Periodic h) (ck : ContDiff ℝ 2 k) (pk : Periodic k)
    (a : HarmonicSide (closure (core i.R i.z)))
    (b : HarmonicSide (closure (core o.R o.z) \ core i.R i.z))
    (d : HarmonicSide (core o.R o.z)ᶜ)
    (ha : v.innerSide.val =ᵐ[volume.restrict (core i.R i.z)] a.Y)
    (hb : v.shell.val =ᵐ[volume.restrict (core o.R o.z \ core i.R i.z)] b.Y)
    (hd : v.outside.val =ᵐ[volume.restrict (core o.R o.z)ᶜ] d.Y) :
    ShapeDerivative i o h k :=
  ShapeDerivative.of_weak oi oo axis ci co nest ch ph ck pk a b d
    ((Lp.memLp v.outside.val).ae_eq hd) (v.innerData.datum.rep ha)
    (v.shellData.datum.rep hb) (v.outerData.datum.rep hd)

end WeakShape
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
