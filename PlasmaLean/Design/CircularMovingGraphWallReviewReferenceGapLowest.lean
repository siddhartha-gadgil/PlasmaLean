/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapZero

/-! # Vanishing of a weak height limit on arbitrary sets of shrinking volume -/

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

variable {D N : Set Space} {Q T : Space → Space} {E : ℝ}

theorem work_sq (m : MemLp Q 2 (volume.restrict D))
    (n : MemLp T 2 (volume.restrict D)) (le : Load.energy D Q ≤ E) :
    (∫ x in D, ⟪Q x,T x⟫)^2 ≤ E * ∫ x in D, ‖T x‖^2 := by
  have pair {R S : Space → Space} (a : MemLp R 2 (volume.restrict D))
      (b : MemLp S 2 (volume.restrict D)) :
      ⟪a.toLp R,b.toLp S⟫ = ∫ x in D, ⟪R x,S x⟫ := by
    rw [shell_inner]
    exact integral_congr_ae (a.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (m.toLp _) (n.toLp _)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    pair m n,pair m m,pair n n] at h
  simp only [real_inner_self_eq_norm_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_right le (integral_nonneg fun _ => sq_nonneg _))

theorem continuous_test (t : ClosedTest N T) : ContinuousOn T N := by
  obtain ⟨U,_,sub,c,_⟩ := t
  exact c.continuousOn.mono sub

theorem restrict_test (t : ClosedTest N T) (d : D ⊆ N) : ClosedTest D T := by
  obtain ⟨U,o,sub,c,e⟩ := t
  exact ⟨U,o,d.trans sub,c,e⟩

theorem small_test (c : IsCompact N) (t : ClosedTest N T) (p : 0 ≤ E) :
    ∃ C : ℝ, ∀ D ⊆ N, MeasurableSet D → ∀ Q : Space → Space, MemLp Q 2 (volume.restrict D) →
      Load.energy D Q ≤ E → (∫ x in D, ⟪Q x,T x⟫)^2 ≤ C * volume.real D := by
  obtain ⟨M,b⟩ := c.exists_bound_of_continuousOn (continuous_test t)
  refine ⟨E*M^2,?_⟩
  intro D d md Q m e
  have n := (t.mem c).mono_measure (Measure.restrict_mono d le_rfl)
  have r : IntegrableOn (fun _ : Space => M^2) D :=
    integrableOn_const (measure_ne_top_of_subset d c.measure_lt_top.ne)
  have a := setIntegral_mono_on n.norm.integrable_sq r md (fun x h =>
    pow_le_pow_left₀ (norm_nonneg _) (b x (d h)) 2)
  rw [setIntegral_const,smul_eq_mul] at a
  exact (work_sq m n e).trans ((mul_le_mul_of_nonneg_left a p).trans_eq (by ring))

variable {ι : Type} {F : Filter ι} [F.NeBot]
    {i : CurvedFace} {l : ℝ} {f : Label} {u : ι → Label}

/-- Compactness lemma on the collar. Weak convergence suffices. In particular
it applies to strong convergence through Weak.of_strong, without geometric
restrictions on the shrinking sets other than inclusion in the fixed collar. -/
theorem lowest (h : Collar i N) (p : 0 < l) (s : Square f) (weak : Weak F u f)
    {Ω : ι → Set Space} {V : ι → Space → Space} (m : ∀ n, MeasurableSet (Ω n))
    (d : ∀ n, Ω n ⊆ N) (v : Tendsto (fun n => volume.real (Ω n)) F (𝓝 0))
    (q : ∀ n, MemLp (V n) 2 (volume.restrict (Ω n))) (e : 0 ≤ E)
    (b : ∀ n, Load.energy (Ω n) (V n) ≤ E)
    (balance : ∀ n T, ClosedTest N T →
      (∫ x in Ω n, ⟪V n x,T x⟫) = facePair i.toTestFace.map (l • i.Y) (u n) T) :
    f =ᵐ[cellMeasure] 0 := by
  apply h.separates p s
  intro T t
  obtain ⟨C,c⟩ := small_test h.compact t e
  have lim := weak.pair (i := i) (X := l • i.Y) (T := T)
    (i.ay.continuous.const_smul l)
    ((continuous_test t).comp_continuous i.ak.continuous fun q => h.sub (mem_range_self q))
  have endpt := v.const_mul C
  rw [mul_zero] at endpt
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  apply le_of_tendsto_of_tendsto (lim.pow 2) endpt
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [← balance n T t]
    exact c _ (d n) (m n) _ (q n) (b n)

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
