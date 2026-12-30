/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterMoving
public import PlasmaLean.Design.CircularMovingGraphAuditWindingFirst

/-! # Uniqueness on the positive branch across different discriminant margins -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy
open Newton.OuterAudit
open scoped RealInnerProductSpace

theorem common_positive {g : MetricData} {t x a b l L r s : ℝ}
    (reg : g.Regular) (ht : t ∈ Icc (0:ℝ) 1)
    (X : TiltGraph (g.H t) (g.V t) l L x a)
    (Y : TiltGraph (g.H t) (g.V t) l L x b) (pl : 0 < l)
    (pr : 0 < r) (ps : 0 < s)
    (k : ∀ z, (z,X.mom z) ∈ g.safe t r)
    (h : ∀ z, (z,Y.mom z) ∈ g.safe t s) :
    b = a ∧ Y.c = X.c ∧ Y.mom = X.mom ∧ fderiv ℝ Y.F = fderiv ℝ X.F := by
  obtain ⟨B,c,C,pB,pc,pC,e⟩ := g.uniform reg
  have u := lt_min pr ps
  let D := (e t ht).domain u pB pc
  have i (z) : (z,X.mom z) ∈ D.S :=
    (pow_le_pow_left₀ u.le (min_le_left r s) 2).trans (k z)
  have j (z) : (z,Y.mom z) ∈ D.S :=
    (pow_le_pow_left₀ u.le (min_le_right r s) 2).trans (h z)
  exact equal_slope X Y pl (by positivity : 0 < c/B^3) (by positivity : 0 < C/(min r s)^3)
    ⟨fun z p m => D.diff z p (D.segment _ _ _ (i z) (j z) p m),
      fun z p m => D.curv z p (D.segment _ _ _ (i z) (j z) p m)⟩ rfl

theorem winding_positive {g : MetricData} {t x b r : ℝ} (reg : g.Regular) (pr : 0 < r)
    {G : TiltGraph (g.H t) (g.V t) (1/2) 2 x b}
    (k : g.Winding t x r b G) : ∀ z, (z,G.mom z) ∈ g.safe t r := by
  intro z
  obtain ⟨e,m,_⟩ := k z
  change r^2 ≤ g.disc t z (G.mom z)
  rw [(g.branch_of_energy (reg.pos z) e (pr.trans_le m)).1]
  exact pow_le_pow_left₀ pr.le m 2

theorem field_unique {K B : Map3} {t x b r s : ℝ}
    (X : WindingTrace K B t x r b) (Y : WindingTrace K B t x s b)
    (eq : fderiv ℝ Y.F = fderiv ℝ X.F) : Y.X = X.X := by
  funext z
  obtain ⟨i,j,_,p,_⟩ := X.flow z
  obtain ⟨v,w,_,q,_⟩ := Y.flow z
  have ortho : ⟪Y.X z-X.X z,fderiv ℝ K z ((v,w)-(i,j))⟫ = 0 := by
    rw [inner_sub_left,Y.dual,X.dual,eq,sub_self]
  rw [map_sub,q,p] at ortho
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ortho)

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
