/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceEstimates

/-! # Closed layer volume of a regular surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank InnerProductSpace
open scoped Classical
namespace Mollifier.Inward
variable {O W : Set Space} {b : Surface O} {d : Space → ℝ}
variable {r h K M q t s : ℝ} {a x y z v : Space}


theorem volume_bound (b : Surface O) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ r ∈ Ioc (0:ℝ) ε,
      volume.real (cthickening r (frontier O)) ≤ B*r := by
  obtain ⟨C,c,u⟩ := b.regular.layer
  refine ⟨1/2,2*C,by norm_num,by positivity,?_⟩
  intro r p
  have i : 0 < 2*r := by linarith [p.1]
  have j := (measure_mono (μ:=volume) (cthickening_subset_thickening' i
    (show r < 2*r by linarith [p.1]) (frontier O))).trans
    (u (2*r) ⟨i,by linarith [p.2]⟩)
  have v := ENNReal.toReal_mono ENNReal.ofReal_ne_top j
  rw [ENNReal.toReal_ofReal (mul_pos c i).le] at v
  exact v.trans_eq (by ring)

end Mollifier.Inward

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
