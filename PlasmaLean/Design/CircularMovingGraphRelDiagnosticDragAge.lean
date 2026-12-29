/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragEnergy

/-! # Integrating the age intervals for a fixed birth mark -/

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

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {t H L D y : ℝ} {g E : ℝ → ℝ}

/-- Age profile at a fixed birth mark, including any fixed positive weight. -/
structure History (g : ℝ → ℝ) (t : ℝ) : Prop where
  pos : ∀ u ∈ Ico 0 t, 0 < g u
  mono : MonotoneOn g (Ico 0 t)
  finite : IntegrableOn g (Ico 0 t)

def channel (y : ℝ) (E g : ℝ → ℝ) : ℝ → ℝ :=
  {u | y < E u}.indicator g

def count (t y : ℝ) (E g : ℝ → ℝ) : ℝ :=
  ∫ u in Ico 0 t, channel y E g u

theorem History.finite_channel (j : History g t) (m : Measurable E) :
    IntegrableOn (channel y E g) (Ico 0 t) :=
  j.finite.indicator (measurableSet_lt measurable_const m)

theorem channel_inside {u : ℝ} (p : y < E u) : channel y E g u = g u :=
  indicator_of_mem (show u ∈ {v | y < E v} from p) _

theorem channel_outside {u : ℝ} (p : E u ≤ y) : channel y E g u = 0 :=
  indicator_of_notMem (show u ∉ {v | y < E v} from not_lt.mpr p) _

theorem History.nn (j : History g t) (y : ℝ) (E : ℝ → ℝ) {u : ℝ} (h : u ∈ Ico 0 t) :
    0 ≤ channel y E g u := by
  rcases lt_or_ge y (E u) with p|p
  · rw [channel_inside p]
    exact (j.pos u h).le
  rw [channel_outside p]

theorem Windows.mem (w : Windows H L D t) : H ∈ Ico 0 t :=
  ⟨w.first.le, (lt_add_of_pos_right _ w.extra).trans_le w.inside⟩

theorem interval_const {a b z : ℝ} (p : a ≤ b) :
    (∫ _u in Ico a b, z) = (b-a)*z := by
  rw [setIntegral_const,Real.volume_real_Ico_of_le p,smul_eq_mul]

theorem count_upper (w : Windows H L D t) (j : History g t) (m : Measurable E)
    (p : ∀ u ∈ Ico 0 t, y < E u → u < H) :
    count t y E g ≤ L*g H := by
  have sub : Ico 0 H ⊆ Ico 0 t := Ico_subset_Ico_right w.mem.2.le
  have f : IntegrableOn (fun _ : ℝ => g H) (Ico 0 t) := by
    exact integrableOn_const (measure_Ico_lt_top.ne)
  calc
    _ ≤ ∫ u in Ico 0 t, (Ico 0 H).indicator (fun _ => g H) u := by
      apply setIntegral_mono_on (j.finite_channel m)
        (f.indicator measurableSet_Ico) measurableSet_Ico
      intro u h
      by_cases a : u < H
      · rw [indicator_of_mem (show u ∈ Ico 0 H from ⟨h.1,a⟩)]
        rcases lt_or_ge y (E u) with b|b
        · rw [channel_inside b]
          exact j.mono h w.mem a.le
        rw [channel_outside b]
        exact (j.pos _ w.mem).le
      rw [indicator_of_notMem (show u ∉ Ico 0 H from fun r => a r.2),
        channel_outside (not_lt.mp (mt (p u h) a))]
    _ = H*g H := by
      rw [setIntegral_indicator measurableSet_Ico,inter_eq_self_of_subset_right sub,
        interval_const w.first.le,sub_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_right w.upper (j.pos _ w.mem).le

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
