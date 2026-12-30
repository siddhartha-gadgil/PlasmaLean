/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapHeights

/-! # The second reference gap with arbitrary thin outer sets -/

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
namespace ReferenceGap
open WallL2
open scoped Classical ComplexConjugate
open Metric
open scoped ENNReal NNReal

variable {i o : CurvedFace} {l a b : ℝ} {N : Set Space}

theorem limiting {F : Filter ℕ} [F.NeBot] (h : Nested i o)
    {P Q : ℕ → Space → Space} {f g : ℕ → Label}
    (u : ∀ n, Inside i l (f n) (P n)) (v : ∀ n, Shell i o l (f n) (g n) (Q n))
    (e : ∀ n, bulk (body i) (P n) + bulk (middle i o) (Q n) ≤ 4)
    {x y : Label} (wx : Weak F f x) (wy : Weak F g y) (zero : y =ᵐ[cellMeasure] 0) :
    ∃ X Y, Inside i l x X ∧ Outside i l (middle i o) x Y ∧
      bulk (body i) X + bulk (middle i o) Y ≤ 4 := by
  obtain ⟨X,Y,s,t,d,G,j,k,px,qy⟩ := two_fields (F := F)
    (fun n => (u n).sq) (fun n => (v n).sq) e
  refine ⟨X,Y,⟨s,?_⟩,⟨t,?_⟩,d⟩
  · intro T b
    have z := px T ((b.mem h.compact).mono_measure (Measure.restrict_mono subset_closure le_rfl))
    have w := wx.pair (i := i) (X := l • i.X) (T := T) (i.ax.continuous.const_smul l)
      ((continuous_test b).comp_continuous i.ak.continuous (fun q => h.inside (mem_range_self q)))
    exact tendsto_nhds_unique z (((w.mono_left k).neg).congr fun n => ((u n).test T b).symm)
  · intro T b
    have z := qy T ((b.mem h.middleCompact).mono_measure
      (Measure.restrict_mono subset_closure le_rfl))
    have r := wx.pair (i := i) (X := l • i.Y) (T := T) (i.ay.continuous.const_smul l)
      ((continuous_test b).comp_continuous i.ak.continuous (fun q => h.near (mem_range_self q)))
    have w := wy.pair (i := o) (X := l • o.X) (T := T) (o.ax.continuous.const_smul l)
      ((continuous_test b).comp_continuous o.ak.continuous (fun q => h.far (mem_range_self q)))
    have vanish : facePair o.toTestFace.map (l • o.X) y T = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [zero] with q eq
      simp only [eq,Pi.zero_apply,zero_mul]
    have lim := (r.sub w).mono_left k
    rw [vanish,sub_zero] at lim
    exact tendsto_nhds_unique z (lim.congr fun n => ((v n).test T b).symm)

/-- Once the first inequality holds, the second inequality holds throughout
a sufficiently small volume range in the outer collar. -/
theorem small_gap (h : Nested i o) (c : Collar o N) (pl : 0 < l)
    (pa : 0 < a) (pb : 0 < b) (first : First i l a (middle i o)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : Set Space, MeasurableSet D → closure D ⊆ N →
      volume.real D < ε → Second i o l a b D := by
  by_contra! bad
  choose D m d r fail using fun n : ℕ => bad (1 / ((n:ℝ)+1)) (by positivity)
  choose f g P Q R s t u v w id e using fun n => Second.failure (fail n)
  have small : Tendsto (fun n => volume.real (D n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg) (fun n => (r n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x,y,sx,eq,zero,F,j,wx,wy⟩ := heights h c pl pa pb m d small s t u v w id e
  obtain ⟨X,Y,k,n,le⟩ := limiting h u v
    (fun n => (le_add_of_nonneg_right (bulk_nonneg _ _)).trans (e n)) wx wy zero
  have a := (first x X Y sx k n).trans le
  rw [mul_assoc,eq,mul_one] at a
  norm_num at a

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
