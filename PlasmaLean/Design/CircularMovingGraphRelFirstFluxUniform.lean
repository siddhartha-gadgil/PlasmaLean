/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxSubdivision

/-! # Cancellation between a translating test and the advective current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- Continuity, without any time derivative of the observed density,
suffices to cancel the translational transport on small intervals. -/
theorem uniform_cancel {G : ℝ → ℝ} {A : ℝ × ℝ → ℝ}
    (p : 0 ≤ T) (c : ContinuousOn A (Icc 0 T ×ˢ Icc 0 T))
    (h : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc a T,
      |G b - G a - (∫ u in a..b, A (a,u) - A (u,b))| ≤ K*(b-a)) :
    |G T - G 0| ≤ K*T := by
  apply subdivide p
  intro ε q
  have j := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous c
  obtain ⟨d,l,e⟩ := Metric.uniformContinuousOn_iff.mp j ε q
  refine ⟨d,l,?_⟩
  intro a ha b hb k
  have y : |∫ u in a..b, A (a,u) - A (u,b)| ≤ ε*(b-a) := by
    rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hb.1)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u r₀
    have r := uIoc_subset_uIcc r₀
    rw [uIcc_of_le hb.1] at r
    have m : u ∈ Icc 0 T := ⟨ha.1.trans r.1,r.2.trans hb.2⟩
    have f : dist (a,u) (u,b) < d := by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr r.1),abs_of_nonpos (sub_nonpos.mpr r.2)]
      constructor <;> linarith only [r.1,r.2,k]
    exact le_of_lt ((dist_eq_norm _ _).symm.trans_lt
      (e _ (show (a,u) ∈ Icc 0 T ×ˢ Icc 0 T from ⟨ha,m⟩)
        _ (show (u,b) ∈ Icc 0 T ×ˢ Icc 0 T from ⟨m,ha.1.trans hb.1,hb.2⟩) f))
  have w := h a ha b hb
  rw [abs_le] at w y ⊢
  constructor <;> linarith only [w.1,w.2,y.1,y.2]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
