/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAngularBound

/-! # Cauchy--Schwarz for total shape energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace

open Newton

private theorem side_inner {μ : Measure Space} {v w : Space → Space}
    (mv : MemLp v 2 μ) (mw : MemLp w 2 μ) :
    ⟪mv.toLp v, mw.toLp w⟫ = ∫ x, ⟪v x,w x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mv.coeFn_toLp,mw.coeFn_toLp] with x hx hy
  rw [hx,hy]

private theorem side_cauchy {μ : Measure Space} {v w : Space → Space}
    (mv : MemLp v 2 μ) (mw : MemLp w 2 μ) :
    (∫ x, ⟪w x,v x⟫ ∂μ)^2 ≤ (∫ x, ⟪v x,v x⟫ ∂μ) * (∫ x, ⟪w x,w x⟫ ∂μ) := by
  rw [← side_inner mw mv, ← side_inner mv mv, ← side_inner mw mw,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,mul_comm,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

private theorem cauchy_add {x y a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : x^2 ≤ a*b) (hy : y^2 ≤ c*d) :
    (x+y)^2 ≤ (a+c)*(b+d) := by
  have p := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha hb)
  have t : (2*x*y)^2 ≤ (a*d+b*c)^2 := by
    nlinarith only [sq_nonneg (a*d-b*c),p]
  have u := (sq_le_sq.mp t).trans (abs_of_nonneg
    (add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc))).le
  nlinarith only [hx,hy,(le_abs_self _).trans u]

private theorem compact_mem {D U K : Set Space} (a : HarmonicSide D) (ck : IsCompact K)
    (sub : U ⊆ K) : MemLp a.Y 2 (volume.restrict U) :=
  (memLp_two_iff_integrable_sq_norm a.cy.continuous.aestronglyMeasurable).2
    ((a.cy.continuous.norm.pow 2).continuousOn.integrableOn_compact ck |>.mono_set sub)

open CurvedFace

/-- Sum the three volume and two area inequalities before taking square roots. -/
theorem totalEnergy_cauchy {i o : CurvedFace} {h k g l : Label}
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (a : ShapeDerivative i o h k) (b : ShapeDerivative i o g l)
    (ch : Continuous h) (ck : Continuous k) (cg : Continuous g) (cl : Continuous l) :
    |totalEnergy a b| ≤ Real.sqrt (totalEnergy a a) * Real.sqrt (totalEnergy b b) := by
  have p := (weightedRow_nonneg i h).trans a.parts_le.2.2.2.1
  rw [← Real.sqrt_mul p,← Real.sqrt_sq_eq_abs (totalEnergy a b)]
  apply Real.sqrt_le_sqrt
  have pos (D : Set Space) (v : Space → Space) :
      0 ≤ ∫ x in D, ⟪v x,v x⟫ := integral_nonneg fun _ => real_inner_self_nonneg
  have m := side_cauchy (compact_mem a.innerSide ci subset_closure)
    (compact_mem b.innerSide ci subset_closure)
  have sub : core o.R o.z \ core i.R i.z ⊆ closure (core o.R o.z) :=
    sdiff_subset.trans subset_closure
  have n := side_cauchy (compact_mem a.shell co sub) (compact_mem b.shell co sub)
  have r := side_cauchy a.finite b.finite
  unfold totalEnergy ShapeDerivative.magnetic
  refine cauchy_add ?_ ?_ (weightedRow_nonneg o k) (weightedRow_nonneg o l)
    (cauchy_add ?_ ?_ (weightedRow_nonneg i h) (weightedRow_nonneg i g)
      (cauchy_add ?_ ?_ (pos _ _) (pos _ _)
        (cauchy_add (pos _ _) (pos _ _) (pos _ _) (pos _ _) m n) r)
      (weightedRow_cauchy i ch cg)) (weightedRow_cauchy o ck cl)
  all_goals repeat' first | apply add_nonneg | apply pos | apply weightedRow_nonneg

end PlasmaLean.Circular.CoilControl.SmoothBoundary
