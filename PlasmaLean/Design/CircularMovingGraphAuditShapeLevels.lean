/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeAudit

/-! # Dense compact inclusions and physical mass shifts on the full Sobolev scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

variable {r : ℕ}
open Frequency

abbrev down : Pair →L[ℝ] Pair := (loseOne id).prodMap (loseOne id)

theorem down_compact : IsCompactOperator down := by
  have a := (single_compact.comp_clm (ContinuousLinearMap.fst ℝ ScalarModes ScalarModes)).clm_comp
    (ContinuousLinearMap.inl ℝ ScalarModes ScalarModes)
  have b := (single_compact.comp_clm (ContinuousLinearMap.snd ℝ ScalarModes ScalarModes)).clm_comp
    (ContinuousLinearMap.inr ℝ ScalarModes ScalarModes)
  convert a.add b using 1
  ext x <;> simp [down]

theorem down_dense : DenseRange down := by
  apply (pairTrials_dense 19).mono
  rintro x hx
  obtain ⟨m,u,rfl⟩ := mem_iUnion.mp hx
  refine ⟨pairBuild 20 m u,Prod.ext ?_ ?_⟩
  · apply (show Function.Injective (values (s := 19) (by norm_num)) from
      (injective_iff_map_eq_zero _).mpr (values_faithful _))
    change synthesis 19 (loseOne id _) = _
    rw [synthesis_loseOne]
    exact (height_build 20 (square_symm m) u false).trans (height_build 19 (square_symm m) u false).symm
  · apply (show Function.Injective (values (s := 19) (by norm_num)) from
      (injective_iff_map_eq_zero _).mpr (values_faithful _))
    change synthesis 19 (loseOne id _) = _
    rw [synthesis_loseOne]
    exact (height_build 20 (square_symm m) u true).trans (height_build 19 (square_symm m) u true).symm

theorem pairing_left (hr : 4 ≤ r) (i o : CurvedFace) (l : ℝ) (y : Pair) :
    Continuous ((pairing hr i o l).flip y) := by
  change Continuous (fun x : Pair => l * (weightedRow i (synthesis (r+1) x.1) (synthesis r y.1)
      + weightedRow o (synthesis (r+1) x.2) (synthesis r y.2)))
  simp_rw [weightedRow_comm i (synthesis (r+1) _), weightedRow_comm o (synthesis (r+1) _),
    ← synthesis_loseOne r]
  let t := spectralTrace hr
  exact continuous_const.mul
    (((area_continuous i (synthesis_continuous hr y.1) t.row (synthesis_continuous hr)).comp
      ((loseOne id).continuous.comp continuous_fst)).add
    ((area_continuous o (synthesis_continuous hr y.2) t.row (synthesis_continuous hr)).comp
      ((loseOne id).continuous.comp continuous_snd)))

def Shift (i o : CurvedFace) (r : ℕ) (x y : Pair) :=
  synthesis r y.1 = massShift i (synthesis (r+1) x.1) ∧
  synthesis r y.2 = massShift o (synthesis (r+1) x.2)

theorem shifts (i o : CurvedFace) (hr : 4 ≤ r) :
    ∃ M : Pair →L[ℝ] Pair, M ∈ closure {F | FiniteDimensional ℝ F.range} ∧
      ∀ x, Shift i o r x (M x) := by
  let t := spectralTrace hr
  have mul (u : CurvedFace) (y : ScalarModes) :
      ∃ z, ∀ q, t.row q z = u.jump q * t.row q y := by
    obtain ⟨z,hz⟩ := smooth_multiplier hr u.jump_smooth u.jump_periodic y
    exact ⟨z,hz⟩
  obtain ⟨M,km,hm⟩ := compact_shift i t.row t.faithful (mul i) (loseOne id) single_compact
  obtain ⟨N,kn,hn⟩ := compact_shift o t.row t.faithful (mul o) (loseOne id) single_compact
  exact ⟨M.prodMap N,product_approx (hilbert_approx km) (hilbert_approx kn),fun x =>
    ⟨(hm x.1).trans (congrArg (massShift i) (synthesis_loseOne r x.1)),
      (hn x.2).trans (congrArg (massShift o) (synthesis_loseOne r x.2))⟩⟩

theorem product_shift (i : CurvedFace) (hr : 4 ≤ r) (x : ScalarModes) :
    ∃ y : ScalarModes, synthesis r y = massShift i (synthesis r x) := by
  obtain ⟨z,hz⟩ := smooth_multiplier hr i.jump_smooth i.jump_periodic x
  refine ⟨x-z,?_⟩
  rw [show synthesis r (x-z) = synthesis r x - synthesis r z from map_sub (values hr) x z]
  funext q
  simp only [Pi.sub_apply,hz,massShift,sub_mul,one_mul]

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
