/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitDefining

/-! # The two-sided layer of the entire embedded torus has linear volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Forms Contract Design.RationalStellarator PolynomialField Vacuum
open Fields.QSRank
open scoped Classical

namespace Resolved.Orbit
open InnerProductSpace

variable {K : Plane → Space} {R Z : ℝ → ℝ → ℝ} {U : Set Space}
  {ι : ℝ} {B : Space → Space}

open Flights
open Real (pi)

theorem torus_layer (e : EmbeddedTorus R Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      volume (thickening t (range (Forms.torusMap R Z))) ≤ ENNReal.ofReal (C*t) := by
  obtain ⟨K,lip,sub⟩ := torus_square e.toPeriodicC2Torus
  let a := 2*Real.pi
  have pa : 0 < a := by unfold a; positivity
  let C := (a+1)^2 * ((K:ℝ)+2)^3 * (Real.pi*4/3)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro t ht
  have pt := ht.1
  obtain ⟨N,c,card,cov⟩ := layer_grid pa lip pt ht.2
  let r := t + ((K:ℝ)+1)*t
  have pos : 0 < r := by unfold r; positivity
  have s : thickening t (range (Forms.torusMap R Z)) ⊆ ⋃ j, ball (c j) r := by
    intro x hx
    obtain ⟨y,hy,dy⟩ := mem_thickening_iff.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cov (sub ▸ hy))
    exact mem_iUnion.mpr ⟨j,mem_ball.mpr ((dist_triangle _ y _).trans_lt
      (add_lt_add dy (mem_ball.mp hj)))⟩
  apply (measure_mono s).trans
  apply (measure_iUnion_le _).trans
  simp only [EuclideanSpace.volume_ball_fin_three,tsum_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← ENNReal.ofReal_pow pos.le,← ENNReal.ofReal_mul (by positivity : 0 ≤ r^3),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((a+1)^2/t^2) * (r^3 * (Real.pi*4/3)) := by gcongr
    _ = C*t := by unfold C r; field_simp; ring
variable {h : Space → ℝ}
theorem level_strip (e : EmbeddedTorus R Z) (s : closure U ⊆ near_level (Forms.torusMap R Z) h) :
    ∃ C > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) (1/2),
      volume.real {x ∈ closure U | |h x| ≤ t} ≤ C*t := by
  obtain ⟨C,p,g⟩ := torus_layer e
  refine ⟨2*C,by positivity,?_⟩
  intro t v
  have l : 0 < 2*t := by linarith [v.1]
  have sub : {x ∈ closure U | |h x| ≤ t} ⊆ thickening (2*t) (range (Forms.torusMap R Z)) := by
    rintro x ⟨a,b⟩
    obtain ⟨y,i,k⟩ := interior_subset (s a)
    exact mem_thickening_iff.mpr ⟨y,i,by linarith [v.1]⟩
  have w := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono sub).trans
    (g (2*t) ⟨l,by linarith [v.2]⟩))
  rw [ENNReal.toReal_ofReal (mul_pos p l).le] at w
  exact w.trans_eq (by ring)

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
