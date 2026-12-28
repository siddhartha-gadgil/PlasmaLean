/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityEvents

/-! # From squared rate errors to the cumulative fusion count -/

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

/-- A Cauchy estimate gives a physical integrated reading for the
rate difference, with the full volume factor made explicit. -/
theorem Error.total {D : Set Space} {f : Space → ℝ} {B : ℝ}
    (e : Error D B f) (fd : volume D ≠ ⊤) :
    ‖∫ z in D, f z‖ ≤ Real.sqrt (volume.real D * B) := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using fd.lt_top⟩
  have h := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (show MemLp (fun _ => (1:ℝ)) 2 (volume.restrict D) from memLp_const _) e.mem
  simp only [one_mul,one_pow,setIntegral_const,smul_eq_mul,mul_one] at h
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left e.square ENNReal.toReal_nonneg))

/-- Model-unit rate before multiplying by the common density and the
energy released per event. -/
def count (b : Calibrated) (P : Parameters) (u : ℝ → Space → Cell)
    (D : Set Space) (t : ℝ) := ∫ z in D, Operation.events b P (u t z)

def burn (b : Calibrated) (P : Parameters) (u : ℝ → Space → Cell)
    (D : Set Space) (t : ℝ) := ∫ w in (0:ℝ)..t, count b P u D w

theorem count_int {b : Calibrated} {P : Parameters} {u : ℝ → Space → Cell}
    {M L : ℝ} {D : Set Space} (h : Operation.Cells P M L u)
    (fd : volume D ≠ ⊤) {t : ℝ} (ht : t ∈ Icc 0 10) :
    IntervalIntegrable (count b P u D) volume 0 t ∧
    ∀ t, IntegrableOn (fun z => Operation.events b P (u t z)) D := by
  obtain ⟨F,k,j⟩ := (Operation.events_meter (L:=L) (P:=P) b h.nonneg).extension
  have m : StronglyMeasurable (fun z : ℝ × Space => Operation.events b P (u z.1 z.2)) := by
    simp_rw [← fun z : ℝ × Space => j _ (h.packed z.1 z.2)]
    exact k.comp_stronglyMeasurable h.meas
  have bound (t : ℝ) := bounded_integral fd
    (show Measurable (fun z => Operation.events b P (u t z)) from
      (m.comp_measurable (measurable_const.prodMk measurable_id)).measurable)
    (fun z => (Operation.event_bound b (h.packed t z)).1)
    (fun z => (Operation.event_bound b (h.packed t z)).2)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr ?_,fun t => (bound t).1⟩
  have k : StronglyMeasurable (count b P u D) :=
    m.integral_prod_right' (ν:=volume.restrict D)
  have a : IntegrableOn (fun _ => volume.real D * P.rate) (Ioc 0 t) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine a.mono' k.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  have p : 0 ≤ count b P u D w :=
    integral_nonneg fun z => (Operation.event_bound b (h.packed w z)).1
  rw [Real.norm_of_nonneg p]
  exact (bound w).2

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
