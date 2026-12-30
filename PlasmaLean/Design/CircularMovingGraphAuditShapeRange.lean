/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeShift

/-! # Closed range and the exact annihilator characterization -/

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

namespace Region
variable (e : Region i o) {L M : Pair →L[ℝ] Pair}

theorem index_zero (a : e.Rows L) :
    L.IsFredholm ∧ Module.finrank ℝ L.ker = Module.finrank ℝ (Pair ⧸ L.range) := by
  obtain ⟨M,k,b⟩ := shifts i o (by norm_num : 4 ≤ 18)
  exact approx_fredholm (e.invertible a b) (by rw [sub_sub_cancel]; exact k)

theorem range_iff (a : e.Rows L) {l : ℝ} (pl : 0 < l) (y : Pair) :
    y ∈ L.range ↔ ∀ x, L x = 0 → areaPair i o l x y = 0 := by
  constructor
  · rintro ⟨z,rfl⟩ x h
    change areaPair i o l x (L z) = 0
    rw [e.symmetric a l,h,map_zero]
  intro ann
  by_contra out
  obtain ⟨f,idx⟩ := e.index_zero a
  obtain ⟨sep,inj⟩ := pairing_perfect (r := 18) (by norm_num) i o pl
  let : IsClosed (L.range : Set Pair) := f.isClosed_range
  have nz : (Submodule.Quotient.mk y : Pair ⧸ L.range) ≠ 0 :=
    mt (Submodule.Quotient.mk_eq_zero _).mp out
  obtain ⟨w,_,hw⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr nz)
  have van : ∀ y ∈ L.range, (w.comp L.range.mkQL) y = 0 := by
    intro z hz
    change w (Submodule.Quotient.mk z) = 0
    rw [(Submodule.Quotient.mk_eq_zero L.range).mpr hz,map_zero]
  obtain ⟨x,hx⟩ := kernel_representation f idx _ (e.symmetric a l) inj _ van
  have ker : L x = 0 := sep _ fun z => by
    rw [e.symmetric a l,← hx]
    exact van _ ⟨z,rfl⟩
  exact (norm_ne_zero_iff.mpr nz) (hw.symm.trans ((hx y).trans (ann x ker)))

end Region

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
