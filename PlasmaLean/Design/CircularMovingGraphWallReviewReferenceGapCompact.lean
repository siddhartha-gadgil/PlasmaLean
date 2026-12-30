/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapStrong

/-! # Compactness of physical heights with bounded paired bulk energies -/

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

open HalfAudit

variable {ι : Type} {F : Filter ι} {u : ι → Label} {f : Label} {i : CurvedFace}

theorem product (h : Square f) (su : ∀ n, Square (u n))
    (t : Tendsto (fun n => mass (u n - f)) F (𝓝 0)) {g : Label} (c : Continuous g) :
    Tendsto (fun n => (mul_mem (su n) c).toLp (fun q => u n q * g q))
      F (𝓝 ((mul_mem h c).toLp (fun q => f q * g q))) := by
  obtain ⟨C,_,bd⟩ := WallL2.bounded c
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim := (t.const_mul (C^2)).sqrt
  rw [mul_zero,sqrt_zero] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
  apply Real.le_sqrt_of_sq_le
  rw [← MemLp.toLp_sub (mul_mem (su n) c) (mul_mem h c),norm_sq,mass,mass,
    ← integral_const_mul]
  apply integral_mono_ae ((mul_mem (su n) c).sub (mul_mem h c)).integrable_sq
    (((su n).sub h).integrable_sq.const_mul (C^2))
  filter_upwards [bd] with q hq
  rw [Real.norm_eq_abs] at hq
  simp only [Pi.sub_apply,← sub_mul,mul_pow]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp hq).1 (abs_le.mp hq).2) (sq_nonneg _)

theorem row_limit (i : CurvedFace) (h : Square f) (su : ∀ n, Square (u n))
    (t : Tendsto (fun n => mass (u n - f)) F (𝓝 0)) :
    Tendsto (fun n => weightedRow i (u n) (u n)) F (𝓝 (weightedRow i f f)) := by
  have c : Continuous i.area := jac_cont i.toClockFace
  have s := product h su t (continuous_const (y:=(1:ℝ)))
  simp only [mul_one] at s
  have a := (product h su t c).inner (𝕜 := ℝ) s
  simpa only [WallL2.pairing,weightedRow,mul_comm (f _) (i.area _),
    mul_comm (u _ _) (i.area _)] using a

theorem cluster [F.NeBot] {N : Set Space} {l E D : ℝ} (p : 0 < l)
    (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N)
    {Ω₁ Ω₂ : ι → Set Space} {Q₁ Q₂ : ι → Space → Space}
    (su : ∀ n, Square (u n))
    (x : ∀ n, Balance i N (Ω₁ n) (u n) ((l • i.X) ∘ i.toTestFace.map) (Q₁ n) (-1))
    (y : ∀ n, Balance i N (Ω₂ n) (u n) ((l • i.Y) ∘ i.toTestFace.map) (Q₂ n) 1)
    (m : ∀ n, Load.energy (Ω₁ n) (Q₁ n) + Load.energy (Ω₂ n) (Q₂ n) ≤ E)
    (r : ∀ n, weightedRow i (u n) (u n) ≤ D) :
    ∃ f : Label, Square f ∧ ∃ G, G.NeBot ∧ G ≤ F ∧ Weak G u f ∧
      Tendsto (fun n => weightedRow i (u n) (u n)) G (𝓝 (weightedRow i f f)) := by
  obtain ⟨A,g⟩ := geometry i
  obtain ⟨f,s,G,j,a,w⟩ := weak_cluster (F := F) su (fun n =>
    (g.mass (su n)).trans (mul_le_mul_of_nonneg_left (r n) g.nonneg))
  obtain ⟨M,b⟩ := estimate p op sub E D
  exact ⟨f,s,G,j,a,w,row_limit i s su (w.strong s su
    (fun n => b _ _ _ _ _ (su n) (x n) (y n) (m n) (r n)))⟩

theorem row_zero (i : CurvedFace) (h : f =ᵐ[cellMeasure] 0) :
    weightedRow i f f = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h] with q e
  simp only [e,Pi.zero_apply,mul_zero]

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
