/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatDeposit

/-! # Integrable local and cumulative meters for every cut -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical


variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)

theorem meter_time {P : Parameters} {f : Cell → ℝ} (a : Operation.Cells P M L U)
    (m : Operation.Meter P M L B f) {D : Set Space} (finite : volume D ≠ ⊤) :
    IntegrableOn (fun t => ∫ z in D, f (U t z)) (Icc (0:ℝ) 10) := by
  have u : Measurable (Function.uncurry (fun t z => f (U t z))) := by
    simpa only [one_mul] using (m.bounded a 1).meas
  have v := u.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict D)
  refine (integrableOn_const (C:=B * volume.real D) measure_Icc_lt_top.ne).mono'
    v.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  refine norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr finite) (fun z _ => ?_)
  have k := m.bound _ (a.packed t z)
  exact (Real.norm_of_nonneg k.1).trans_le k.2

theorem meter_integrable (tr : Trace d.profile d.evolution U)
    {f : Cell → ℝ} (m : Operation.Meter b₀.P (b₀.P.A+10*b₀.N) L B f)
    (D : Set Space) :
    IntegrableOn (fun t => ∫ z in D, f (U t z)) (Icc (0:ℝ) 10) := by
  let A := closedBall (0:Space) (Λ*b₀.R+10)
  have p : volume (D ∩ A) ≠ ⊤ := ne_top_of_le_ne_top measure_closedBall_lt_top.ne
    (measure_mono inter_subset_right)
  apply (meter_time (Operation.cells_of_traces b₀.box tr) m p).congr
  filter_upwards with t
  have e : A.indicator (fun z => f (U t z)) = (fun z => f (U t z)) := by
    funext z
    by_cases i : z ∈ A
    · exact indicator_of_mem i _
    rw [indicator_of_notMem i,tr.spatial _ _ i,m.vacuum]
  have k : MeasurableSet A := measurableSet_closedBall
  exact ((congrArg (fun f => ∫ z in D, f z) e.symm).trans (setIntegral_indicator k)).symm

theorem deposit_integrable (tr : Trace d.profile d.evolution U)
    (ht : t ∈ Icc 0 10) (D : Set Space) :
    IntervalIntegrable (fun s => ∫ z in D, Operation.deposit v.a.p (U s z)) volume 0 t := by
  have i := meter_integrable d tr (Operation.deposit_meter v.a.p b₀.box) D
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  exact i.mono_set (Icc_subset_Icc_right ht.2)

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
