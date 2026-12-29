/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWork

/-! # Smoothing a small tangential density with prescribed error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallL2

open scoped Classical

variable {i : CurvedFace} {D : Set Space}

/-- Move just the tangential density in the surface functional.
All the domains and test fields in this lemma are fixed. -/
theorem error (h : i.LoadStokes D) (sub : range i.toTestFace.map ⊆ closure D)
    {η : ℝ} (pe : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V W : Plane → Space} {f : Plane → ℝ},
      Continuous V → SmallTangential i (V-W) δ → ContDiff ℝ 1 f → Periodic f →
      ∀ {A : Space → Space}, ClosedTest (closure D) A →
      (i.loadWork f V A - i.loadWork f W A)^2 ≤ η*i.loadHalf f*(∫ x in D, ‖A x‖^2) := by
  obtain ⟨C,p,b⟩ := work h
  refine ⟨√(η/C),by positivity,?_⟩
  intro V W f cv err cf pf A test
  have cw : Continuous W := by simpa using cv.sub err.cont
  have ca : Continuous (A ∘ i.toTestFace.map) := by
    obtain ⟨_,_,m,c,_⟩ := test
    exact c.continuousOn.comp_continuous i.ak.continuous (fun _ => m (sub (mem_range_self _)))
  rw [← loadWork_sub cf.continuous cv cw ca]
  have y := b test ca cf pf err
  rwa [Real.sq_sqrt (by positivity : 0 ≤ η/C),mul_div_cancel₀ η p.ne'] at y

structure SmallTraces (i o : CurvedFace) (l : ℝ) (X Y U V : Plane → Space) (δ : ℝ) : Prop where
  a : SmallTangential i (i.traceVector l i.X - X) δ
  b : SmallTangential i (i.traceVector l i.Y - Y) δ
  c : SmallTangential o (o.traceVector l o.X - U) δ
  d : SmallTangential o (o.traceVector l o.Y - V) δ


/-- A half-tolerance on the C¹ multiplier leaves room for a smooth
approximation at the original tolerance. -/
theorem SmallTangential.smooth {Z X : Map3} {δ ε : ℝ}
    (h : SmallTangential i (Z-X) (δ/2)) (pd : 0 < δ) (pe : 0 < ε) :
    ∃ Y : Map3, i.SmallTangential (Z-Y) δ ∧ SmallTangential i (X-Y) ε := by
  obtain ⟨r,small,e⟩ := h
  choose u cu pu eu using fun k => approximate (small k).smooth (small k).per
    (min ε (δ/2)) (lt_min pe (half_pos pd))
  let P := fun (v : Fin 3 → Label) (q : Plane) => (i.area q^2 * i.speed q) •
    (v 0 q • cross (i.N q) (coordVec 0) + v 1 q • cross (i.N q) (coordVec 1) +
      v 2 q • cross (i.N q) (coordVec 2))
  have b (k : Fin 3) : CurvedFace.SmallLabel (u k) δ := by
    refine ⟨(cu k).of_le (by norm_num),pu k,?_⟩
    intro q hq
    have step {E : Type} [NormedAddCommGroup E] {x y : E} (a : ‖x‖ ≤ δ/2)
        (c : ‖x-y‖ ≤ min ε (δ/2)) : ‖y‖ ≤ δ := by
      have t := norm_sub_le x (x-y)
      rw [sub_sub_cancel] at t
      linarith only [a,c.trans (min_le_right _ _),t]
    exact ⟨step ((small k).small q hq).1 (eu k q).1,
      step ((small k).small q hq).2 (eu k q).2⟩
  have s (k : Fin 3) : SmallLabel (u k - r k) ε := by
    refine ⟨((cu k).of_le (by norm_num)).sub (small k).smooth,
      ⟨fun x y => by simp [(pu k).first,(small k).per.first],
        fun x y => by simp [(pu k).second,(small k).per.second]⟩,?_⟩
    intro q _
    rw [Pi.sub_apply,fderiv_sub ((cu k).differentiable (by simp) _)
      ((small k).smooth.differentiable one_ne_zero _)]
    constructor <;> rw [norm_sub_rev]
    · exact (eu k q).1.trans (min_le_left _ _)
    · exact (eu k q).2.trans (min_le_left _ _)
  refine ⟨Z-P u,⟨u,b,by rw [sub_sub_cancel]; intro q; rfl⟩,u-r,s,?_⟩
  intro q
  change X q - (Z q - P u q) = P (u-r) q
  have a : Z q-X q = P r q := e q
  have dif : P (u-r) q = P u q - P r q := by
    simp only [P,Pi.sub_apply,sub_smul,smul_add,smul_sub]
    abel
  rw [dif,← a]
  abel

end WallL2

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
