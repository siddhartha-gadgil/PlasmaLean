/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
import TauCeti.Analysis.Distribution.DuBoisReymond
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditTime

/-! # A continuous time derivative from its distributional equation -/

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
namespace WallLinear
open WallClose

namespace Stress
open Audit


variable {E R : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
    {J : R →L[ℝ] E} {x z : R} {y w : E} {f a : ℝ → R} {g d : ℝ → E}

variable {φ : ℝ → ℝ}


/-- A continuous curve annihilating derivatives of all compactly supported
smooth tests is constant. Apply the interval form of du Bois-Reymond on an
open interval containing the two compared times. -/
theorem constant (c : Continuous f)
    (h : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → average (deriv φ) f = 0) (t : ℝ) :
    f t = f 0 := by
  let a := min 0 t - 1
  let b := max 0 t + 1
  have k : ContinuousOn f (Ioo a b) := c.continuousOn
  obtain ⟨r,e⟩ := k.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero (fun φ p q =>
    h φ p (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (q.trans Ioo_subset_Icc_self)))
  have m : t ∈ Ioo a b := ⟨(sub_one_lt _).trans_le (min_le_right _ _),
    (le_max_right _ _).trans_lt (lt_add_one _)⟩
  have n : (0:ℝ) ∈ Ioo a b := ⟨(sub_one_lt _).trans_le (min_le_left _ _),
    (le_max_left _ _).trans_lt (lt_add_one _)⟩
  exact (e m).trans (e n).symm

/-- A continuous field with a continuous distributional derivative is C¹,
with the specified derivative at every time. -/
theorem fundamental (c : Continuous f) (d : Continuous a)
    (h : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      average φ a = -average (deriv φ) f) (t : ℝ) : HasDerivAt f (a t) t := by
  let g := Audit.primitive (f 0) a
  have k : Continuous g := primitive_continuous _ d
  have r (φ : ℝ → ℝ) (p : ContDiff ℝ ∞ φ) (q : HasCompactSupport φ) :
      average (deriv φ) (f-g) = 0 := by
    have p' := p.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
    have v := p'.continuous_deriv le_rfl
    have b := (h φ p q).symm.trans (parts p' q k d (primitive_rate (f 0) d))
    simp only [Audit.average,Pi.sub_apply,smul_sub]
    rw [integral_sub (average_int v q.deriv c) (average_int v q.deriv k)]
    exact sub_eq_zero.mpr (neg_injective b)
  have eq : f = g := by
    funext z
    apply sub_eq_zero.mp
    refine (constant (c.sub k) r z).trans ?_
    simp [g]
  rw [eq]
  exact primitive_rate _ d t

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
