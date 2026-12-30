/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterPositive

/-! # Identification of the launch on the entire positive branch -/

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

def wide {K B : Map3} {t x r b : ℝ}
    (a : WindingTrace K B t x r b) : WideTrace K B t x r b :=
  ⟨a.F,a.A,a.X,a.c,a.af,a.aa,a.ax,a.fx,a.fu,a.px,a.pu,
    fun z => by obtain ⟨u,v⟩ := a.jac z; exact ⟨by linarith,by linarith⟩,
    a.xa,a.xu,a.dual,a.jump,a.flow⟩

theorem unique_trace {K B : Map3} {t x r s b e : ℝ}
    (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (reg : (induced K B).Regular) (ht : t ∈ Icc (0:ℝ) 1)
    (a : WideTrace K B t x r b) (v : WindingTrace K B t x s e)
    (pr : 0 < r) (ps : 0 < s) :
    e = b ∧ fderiv ℝ v.F = fderiv ℝ a.F ∧ v.X = a.X := by
  obtain ⟨X,f,_,i⟩ := a.tilt imm pr
  obtain ⟨Y,g,_,j⟩ := (wide v).tilt imm ps
  obtain ⟨p,_,_,h⟩ := common_positive reg ht X Y (by norm_num) pr ps
    (i r pr.le le_rfl) (j s ps.le le_rfl)
  rw [f,g] at h
  change fderiv ℝ v.F = fderiv ℝ a.F at h
  refine ⟨p,h,?_⟩
  funext z
  obtain ⟨c,d,_,u,_⟩ := a.flow z
  obtain ⟨k,l,_,q,_⟩ := v.flow z
  have ortho : inner ℝ (v.X z-a.X z) (fderiv ℝ K z ((k,l)-(c,d))) = 0 := by
    rw [inner_sub_left,v.dual,a.dual,h,sub_self]
  rw [map_sub,q,u] at ortho
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ortho)

theorem same_trace {K B : Map3} {t x r s b : ℝ}
    (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (reg : (induced K B).Regular) (ht : t ∈ Icc (0:ℝ) 1)
    (a : WindingTrace K B t x r b) (pr : 0 < r) (ps : 0 < s)
    {e : ℝ} (v : WindingTrace K B t x s e)
    {l : ℝ} (inv : InverseControl v.A l) :
    ∃ h : WindingTrace K B t x s b, h.X = a.X ∧ InverseControl h.A l := by
  obtain ⟨p,_,e⟩ := unique_trace imm reg ht (wide a) v pr ps
  subst b
  exact ⟨v,e,inv⟩

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
