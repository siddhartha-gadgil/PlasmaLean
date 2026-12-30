/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapTail

/-! # Weak heights converge strongly under the uniform half-order estimate -/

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

variable {ι : Type} {F : Filter ι} {u : ι → Label} {f : Label} {M : ℝ}

theorem Weak.finite (w : Weak F u f) (s : Square f) (su : ∀ n, Square (u n))
    (S : Finset FaceMode) :
    Tendsto (fun n => mass (approx (u n) S)) F (𝓝 (mass (approx f S))) := by
  simp_rw [mass_approx]
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro k _
  have part (a : ℂ) :
      Tendsto (fun n => (a * conj (loadCoeff (u n) k)).re) F
        (𝓝 (a * conj (loadCoeff f k)).re) := by
    let v : Label := fun q => (a * faceWave k q).re
    have cv : Continuous v := Complex.continuous_re.comp
      (continuous_const.mul (faceWave_diff k).continuous)
    have eq (g : Label) (h : Square g) :
        (∫ q, g q * v q ∂cellMeasure) / (2*π)^2 = (a * conj (loadCoeff g k)).re := by
      have e := poly_pair {k} (fun _ => a) h
      simp only [facePoly,Finset.sum_singleton] at e
      rw [show (fun q => g q * v q) = (fun q => (a * faceWave k q).re * g q)
        from funext fun _ => mul_comm _ _,e,mul_div_cancel_left₀ _ (by positivity)]
    have lim := (w v (mem cv 2)).div_const ((2*π)^2)
    simp_rw [eq f s,fun n => eq (u n) (su n)] at lim
    exact lim
  have t := ((part 1).pow 2).add ((part Complex.I).pow 2)
  simp_rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simpa [Complex.mul_re,sq] using t

theorem Weak.strong (w : Weak F u f) (s : Square f) (su : ∀ n, Square (u n))
    (h : ∀ n, Estimate (u n) M) :
    Tendsto (fun n => mass (u n - f)) F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨S,b⟩ := tail M (by linarith : 0 < ε/2)
  have d := (w.finite s su S).add_const (mass f)
  have t := d.sub ((w f s).const_mul 2)
  have l : mass (approx f S) + mass f - 2 * (∫ q, f q * f q ∂cellMeasure) < ε/2 := by
    have a := mass_nonneg (approx f S - f)
    rw [mass_error S s] at a
    rw [show (∫ q, f q * f q ∂cellMeasure) = mass f by simp [mass,sq] ]
    linarith
  filter_upwards [t.eventually (gt_mem_nhds l)] with n hn
  change mass (approx (u n) S) + mass f - 2 * (∫ q, u n q * f q ∂cellMeasure) < ε/2 at hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mass_nonneg _),mass_sub (su n) s]
  linarith only [hn,b _ (su n) (h n)]

theorem weak_cluster [F.NeBot] (su : ∀ n, Square (u n)) {R : ℝ}
    (b : ∀ n, mass (u n) ≤ R) :
    ∃ f : Label, Square f ∧ ∃ G, G.NeBot ∧ G ≤ F ∧ Weak G u f := by
  have bd : ∀ᶠ n in F, ‖(su n).toLp (u n)‖ ≤ √R := Eventually.of_forall fun n =>
    Real.le_sqrt_of_sq_le (by rw [norm_sq]; exact b n)
  obtain ⟨y,_,G,j,g,w⟩ := WallLinear.Audit.bounded_cluster bd
  refine ⟨y,Lp.memLp y,G,j,g,?_⟩
  intro v sv
  have z : Tendsto (fun n => ⟪(su n).toLp (u n),sv.toLp v⟫) G
      (𝓝 ⟪(Lp.memLp y).toLp y,sv.toLp v⟫) := by
    simp only [Lp.toLp_coeFn,real_inner_comm (sv.toLp v) _]
    exact w (innerSL ℝ (sv.toLp v))
  simpa only [WallL2.pairing] using z

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
