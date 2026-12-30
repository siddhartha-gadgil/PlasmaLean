/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOccupationBox

/-! # Finiteness of locally integrable momentum moments on the entire pulse -/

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
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
namespace Occupation
variable {k : Preparation} {c : ℝ} {x : Zone k c 1}
    {i : Fin 4} {G : Space → ℝ≥0∞} {g : Space → ℝ}

theorem finite (x : Zone k c 1) (i : Fin 4) (m : Measurable G)
    (h : ∀ R : ℝ, (∫⁻ p in ball (0:Space) R, G p) < ⊤) :
    moment x i G < ⊤ := by
  have j := Gross.density_support x i
  have l := Gross.density_cont x i
  obtain ⟨C,b⟩ := j.exists_bound_of_continuous l
  obtain ⟨R,u⟩ := (j.isCompact.image continuous_snd).isBounded.subset_ball (0:Space)
  have e (t : ℝ) : Measurable (fun p => ENNReal.ofReal (Gross.density x i (t,p))) :=
    (l.measurable.comp measurable_prodMk_left).ennreal_ofReal
  have a (t : ℝ) : (∫⁻ p, G p ∂Gross.phase x i t) ≤
      ENNReal.ofReal C * ∫⁻ p in ball (0:Space) R, G p := by
    rw [Gross.phase,lintegral_withDensity_eq_lintegral_mul _ (e t) m,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator measurableSet_ball]
    apply lintegral_mono
    intro p
    by_cases v : p ∈ ball (0:Space) R
    · rw [indicator_of_mem v]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        ((le_abs_self (Gross.density x i (t,p))).trans (b _))) _
    have z : Gross.density x i (t,p) = 0 := by
      by_contra ne
      exact v (u ⟨(t,p),subset_tsupport _ ne,rfl⟩)
    simp [z]
  refine lt_of_le_of_lt (lintegral_mono a) ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h R))
    isCompact_Icc.measure_lt_top

def ofReal (g : Space → ℝ) (p : Space) := ENNReal.ofReal (g p)

theorem finite_real (x : Zone k c 1) (i : Fin 4) (m : Measurable g)
    (h : ∀ R : ℝ, IntegrableOn g (ball (0:Space) R)) :
    moment x i (ofReal g) < ⊤ :=
  finite x i m.ennreal_ofReal fun R => lt_of_le_of_lt
    (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (le_abs_self (g p)))
    (by simpa only [HasFiniteIntegral,Real.eNorm_eq_ofReal_abs] using (h R).2)

end Occupation

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
