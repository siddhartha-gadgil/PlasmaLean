/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureDevice

/-! # Recovering a large-window gain from the uncut equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}

open Pulse.Aperture

namespace StoppedRun

variable {F Λ tol δ : ℝ} {d : 0 ≤ P.A+T*N} {hi : Collision.A+7000 ≤ F}
    {h : ∀ i, Measurable (rate i)} {k : MaxwellGroup.Kernel} {s : Sensors}
    (r : StoppedRun v H x y e T p P P₀ R N Q L s Λ k h δ tol)
    (src : Mild.Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P ((Sensors.radial _ d F hi).theta a.p) ((Sensors.radial _ d F hi).gain a.p P)))
    (fl : L ≤ F)
include fl

/-- The uncut law and the measured law coincide on the stopped history
itself. No condition on the original sensor is used. -/
theorem recover_gain (t : ℝ) (ht : t ∈ Icc 0 r.time) :
    r.source.gain h δ t (r.f t) = src.gain h δ t (r.f t) := by
  have box := (r.pulse.evolution.box t ht).mono
    (add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans r.le) src.safe.growth) _)
  have eq : r.source.spatial t (r.f t) = src.spatial t (r.f t) := by
    apply Lp.ext
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      (Lp.stronglyMeasurable _).measurable)).mpr
    filter_upwards [RelFiber.curry_box ENNReal.one_ne_top box,r.sensors t ht,r.raw.1 t ht,
      fibers (r.support t ht),
      RelFiber.lift_ae ENNReal.one_ne_top r.source.joint r.source.lip r.source.zero t (r.f t),
      RelFiber.lift_ae ENNReal.one_ne_top src.joint src.lip src.zero t (r.f t)] with z i j raw c o n
    have v := identify i j.2.1 (read (b := a.p) (d := d) (hd := hi) i j.2.1 c fl) t
    filter_upwards [o,n,v,combined_eq P (s.theta a.p) (Sensors.shift P) j.2.1 (s.gain a.p P) t,
      s.law_eq a.p P t j.1,j.2.2,raw] with y g k l b u w q
    have e := add_right_cancel (w.symm.trans q)
    exact g.symm.trans ((sub_left_inj.mp ((b.trans (u.trans e)).trans l.symm)).trans k)
  rw [Source.gain,Source.gain,rotateGain,rotateGain,eq]

theorem recover_pulse (endTime : r.time = T) :
    Pulse src h masses masses_pos k p r.D δ (Λ*R) r.w r.u₀ r.u r.f := by
  have b := r.full.evolution
  refine ⟨⟨⟨b.equation.cont,?_⟩,b.field,b.box⟩,r.full.fuel,r.full.location,r.full.constraints⟩
  intro t ht
  rw [b.equation.equation t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro l hl
  have g : l ∈ Icc 0 T := uIcc_subset_Icc ⟨le_rfl,p⟩ ht hl
  dsimp only
  rw [r.recover_gain src fl l (endTime.symm ▸ g)]

end StoppedRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
