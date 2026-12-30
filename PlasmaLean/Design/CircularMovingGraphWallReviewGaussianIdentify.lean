/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianAway

/-! # Identifying the first Sobolev limit with the actual Fourier formula -/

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
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

variable {i : CurvedFace} {N : Set Space} {d : ℝ} {χ : ℝ → ℝ}
  {g : Label} {U : Pair}

theorem Finite.value (a : Finite g) (h : Zone i N d) (z : Cut χ d)
    (l : Tendsto (samples h z g) atTop (𝓝 U)) :
    U.1 =ᵐ[volume] extend i d χ (loadCoeff g) := by
  obtain ⟨S,t⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset FaceMode))
  have b := ((continuous_fst.tendsto U).comp l).comp t
  obtain ⟨m,p,e⟩ := (tendstoInMeasure_of_tendsto_Lp b).exists_seq_tendsto_ae
  have k : ∀ᵐ x : Space, x ∉ range i.toTestFace.map := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using i.torus_null
  have c : ∀ᵐ x : Space, ∀ n : ℕ, (samples h z g (S n)).1 x = lift i d χ g (S n) x :=
    ae_all_iff.mpr fun n => (h.test z g (S n)).val_mem.coeFn_toLp
  filter_upwards [k,c,e] with x hx y u
  exact tendsto_nhds_unique u (((a.limit_off i d χ hx).comp
    (t.comp p.tendsto_atTop)).congr' (Eventually.of_forall (fun n => (y _).symm)))

theorem Finite.support (a : Finite g) (h : Zone i N d) (z : Cut χ d)
    (l : Tendsto (samples h z g) atTop (𝓝 U)) :
    ∃ K : Set Space, IsCompact K ∧ K ⊆ N ∧ ∀ᵐ x : Space, x ∉ K → U.1 x = 0 := by
  refine ⟨_,(compact_cellBand _).image (i.tube_analytic i.normal_analytic).continuous,
    h.subset,?_⟩
  filter_upwards [a.value h z l] with x e
  intro xk
  rw [e]
  exact image_eq_zero_of_notMem_tsupport (fun t => xk (h.support (z.reversed.off _) t))

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
