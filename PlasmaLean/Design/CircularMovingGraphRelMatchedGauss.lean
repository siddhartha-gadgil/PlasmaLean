/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMagnetic

/-! # The signed vector Gauss law for each area measure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
namespace Mollifier
variable {I O : Set Space} {x : Space} {r R M : ℝ}
  {Y V : Space → Space} {μ : Measure Space}
variable {b : Surface O} {d : Space → ℝ}

def VectorGauss (b : Surface O) (d : Space → ℝ) : Prop :=
  ∀ Z : Space → Space, ContDiff ℝ 1 Z →
    ∫ y in O, fieldDiv Z y = -(∫ y, ⟪Z y,gradient d y⟫ ∂areaMeasure b)

theorem Level.normal_continuous (h : Level b d) : Continuous (gradient d) :=
  (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
    (h.smooth.continuous_fderiv (by norm_num))

theorem vector_moved {Ψ : Space ≃ₜ Space} {f : CurvedFace}
    (r : RegularMove Ψ) (o : f.Outward (PhaseData.core f.R f.z))
    (axis : Axis.circle 0 ∈ PhaseData.core f.R f.z)
    (ci : IsCompact (closure (PhaseData.core f.R f.z)))
    (e : Ψ '' PhaseData.core f.R f.z = O) (op : Cuts.Regular O)
    (j : ∀ q, movedPoint Ψ f q ∈ frontier O)
    (h : Level (moved r o axis ci e op j) d) :
    VectorGauss (moved r o axis ci e op j) d := by
  intro Z c
  have t := r.gauss f o axis ci c
  rw [e,movedFlux] at t
  rw [t,area_integral (c.continuous.inner h.normal_continuous).aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  rw [r.flux_eq,smul_eq_mul]
  have a : gradient d (movedPoint Ψ f q) = movedNormal Ψ f q := h.normal q
  exact congrArg (fun n => movedArea Ψ f q * ⟪Z (movedPoint Ψ f q),n⟫) a.symm

variable {τ β : ℝ} {v : Device τ β}

theorem inner_gauss (h : Level (innerFace v) d) : VectorGauss (innerFace v) d :=
  vector_moved _ _ _ _ _ _ _ h

theorem outer_gauss (h : Level (outerFace v) d) : VectorGauss (outerFace v) d :=
  vector_moved _ _ _ _ _ _ _ h

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
