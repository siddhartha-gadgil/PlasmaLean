/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapDetector

/-! # The full set of vanishing collar tests separates all square-integrable heights -/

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

variable {i : CurvedFace} {N : Set Space} {f : Label} {l : ℝ}

theorem no_coefficients (s : Square f) (h : ∀ k, loadCoeff f k = 0) :
    f =ᵐ[cellMeasure] 0 := by
  have g := approx_limit s
  have z (S : Finset FaceMode) : mass (approx f S - f) = mass f := by
    simp [mass_error S s,mass_approx,h]
  simp_rw [z] at g
  have eq : mass f = 0 := tendsto_nhds_unique tendsto_const_nhds g
  rw [← norm_sq s,sq_eq_zero_iff,norm_eq_zero] at eq
  have t := s.coeFn_toLp
  rw [eq] at t
  exact t.symm.trans (Lp.coeFn_zero _ _ _)

theorem Collar.separates (h : Collar i N) (p : 0 < l) (s : Square f)
    (z : ∀ T, ClosedTest N T → facePair i.toTestFace.map (l • i.Y) f T = 0) :
    f =ᵐ[cellMeasure] 0 := by
  have k0 (k : FaceMode) : loadCoeff (WallL2.weighted i f) k = 0 := by
    have a (u : ℂ) (b : u = 1 ∨ u = Complex.I) :
        (u * conj (loadCoeff (WallL2.weighted i f) k)).re = 0 := by
      obtain ⟨T,c,t⟩ := h.coefficient k u b l
      have e := z T c
      rw [t f s] at e
      exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left p.ne')).resolve_left
        (by positivity)
    exact Complex.ext (by simpa using a 1 (Or.inl rfl))
      (by simpa [Complex.mul_re] using a Complex.I (Or.inr rfl))
  filter_upwards [no_coefficients (weighted_square i s) k0] with q hq
  exact (mul_eq_zero.mp (show f q * WallL2.weight i q = 0 from hq)).resolve_right
    (weight_pos i q).ne'

/-- Weak convergence on the angular cell, stated without a choice of
representative for either the test direction or the heights. -/
def Weak {ι : Type} (F : Filter ι) (u : ι → Label) (g : Label) : Prop :=
  ∀ v, Square v →
    Tendsto (fun n => ∫ q, u n q * v q ∂cellMeasure) F (𝓝 (∫ q, g q * v q ∂cellMeasure))

variable {ι : Type} {F : Filter ι} {u : ι → Label}

theorem Weak.pair (h : Weak F u f) {X T : Space → Space}
    (c : Continuous (X ∘ i.toTestFace.map)) (a : Continuous (T ∘ i.toTestFace.map)) :
    Tendsto (fun n => facePair i.toTestFace.map X (u n) T) F
      (𝓝 (facePair i.toTestFace.map X f T)) :=
  h _ (mem (((jac_cont i.toClockFace).smul c).inner a) 2)

theorem Weak.of_strong (su : ∀ n, Square (u n)) (s : Square f)
    (t : Tendsto (fun n => (su n).toLp (u n)) F (𝓝 (s.toLp f))) : Weak F u f := by
  intro v hv
  simpa only [WallL2.pairing] using t.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hv.toLp v))

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
