/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySlice

/-! # Weak limits inherit the sharp time-uniform square-integral estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

namespace Stability

open Pulse

variable {b : Space} {T d L : ℝ}
    {F : ℕ → Spacetime × Space → ℝ} {g h : Spacetime × Space → ℝ}

/-- Every temporal event has the same energy bound per unit
duration. Thus it holds at almost every time with the original
constant, independently of how rapidly the data oscillate. -/
theorem weak_time (wk : Discrepancy.Weak (coneMeasure T b d L) F g)
    (seq : ∀ n, MemLp (F n) 2 (coneMeasure T b d L))
    (mg : MemLp g 2 (coneMeasure T b d L)) (mh : MemLp h 2 (coneMeasure T b d L))
    {Z : ℕ → ℝ} {B : ℝ} (lim : Tendsto Z atTop (𝓝 B)) (nn : 0 ≤ B)
    (est : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      slice b d L (fun z => (F n z-h z)^2) t ≤ Z n) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), slice b d L (fun z => (g z-h z)^2) t ≤ B := by
  have a : Integrable (fun z => (g z-h z)^2) (coneMeasure T b d L) :=
    (memLp_two_iff_integrable_sq (mg.sub mh).aestronglyMeasurable).mp (mg.sub mh)
  apply ae_le_of_forall_setIntegral_le (slices a).1 (integrableOn_const measure_Ioo_lt_top.ne)
  intro D m hm
  let E := {y : Spacetime × Space | y.1.fst ∈ D}
  have me : MeasurableSet E :=
    m.preimage (show Continuous (fun y : Spacetime × Space => y.1.fst) by fun_prop).measurable
  let v := (volume.restrict (Ioo 0 T)).real D
  have vpos : 0 ≤ v := ENNReal.toReal_nonneg
  rw [sliced a m,setIntegral_const,smul_eq_mul]
  apply weak_square (restrict wk me) (fun n => (seq n).restrict E)
    (mg.restrict E) (mh.restrict E) (lim.const_mul v) (mul_nonneg vpos nn)
  filter_upwards [est] with n h₀
  have c : Integrable (fun z => (F n z-h z)^2) (coneMeasure T b d L) :=
    (memLp_two_iff_integrable_sq ((seq n).sub mh).aestronglyMeasurable).mp ((seq n).sub mh)
  rw [← sliced c m]
  exact (integral_mono_ae (slices c).1.integrableOn (integrableOn_const hm.ne)
    (ae_restrict_of_ae h₀)).trans_eq ((setIntegral_const _).trans (smul_eq_mul _ _))

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
