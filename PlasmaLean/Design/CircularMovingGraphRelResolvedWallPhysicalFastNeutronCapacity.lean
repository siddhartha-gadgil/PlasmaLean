/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronRelease

/-! # Integrated D–T counts on arbitrary measurable receivers -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

def production (r : Physical d L hi α K) (A : Set Space) (s : ℝ) :=
  ∫ z in A, Operation.events v.a.p b.P (r.cells s z)

theorem production_bound (r : Physical d L hi α K) (w : volume A ≠ ⊤) :
    StronglyMeasurable (production r A) ∧
      ∀ s, production r A s ≤ volume.real A * b.P.rate := by
  obtain ⟨U,c,l⟩ := (Operation.events_meter v.a.p (P:=b.P) (L:=L) b.box).extension
  have h : StronglyMeasurable (fun z : ℝ × Space => Operation.events v.a.p b.P
      (r.cells z.1 z.2)) := by
    convert c.comp_stronglyMeasurable r.traces.meas using 1
    funext z
    exact (l _ ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩).symm
  refine ⟨h.integral_prod_right' (ν:=volume.restrict A),?_⟩
  intro s
  have g (z) : Operation.events v.a.p b.P (r.cells s z) ∈ Icc 0 b.P.rate :=
    Operation.event_bound v.a.p (L:=L) (M:=b.P.A+10*b.N)
      ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩
  have j : IntegrableOn (fun _ => b.P.rate) A := integrableOn_const w
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => (g z).1) j
    (ae_of_all _ fun z => (g z).2)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]

theorem remainder (r : Physical d L hi α K) (w : volume A ≠ ⊤)
    {T : ℝ} (u : 0 ≤ T) (p : 0 ≤ t) :
    (∫ s in Ioc (0:ℝ) t, production r A s) -
      (∫ s in Ioc (0:ℝ) (t-T), production r A s) ≤ T * (volume.real A * b.P.rate) := by
  obtain ⟨j,g⟩ := production_bound r w
  have z (s : ℝ) : 0 ≤ production r A s := by
    apply integral_nonneg
    intro x
    exact (Operation.event_bound v.a.p (L:=L) (M:=b.P.A+10*b.N)
      (u:=r.cells s x) ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩).1
  have i (l a : ℝ) : IntegrableOn (production r A) (Ioc l a) :=
    (integrableOn_const (C:=volume.real A*b.P.rate) measure_Ioc_lt_top.ne).mono'
      j.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_of_nonneg (z x)).trans_le (g x))
  let a := max 0 (t-T)
  have l : a ≤ t := max_le p (sub_le_self _ u)
  have m : Ioc (0:ℝ) a = Ioc 0 (t-T) := by
    ext x
    simp only [mem_Ioc,a,le_max_iff]
    constructor
    · exact fun h => ⟨h.1,h.2.resolve_left (not_le.mpr h.1)⟩
    exact fun h => ⟨h.1,Or.inr h.2⟩
  have y := intervalIntegral.integral_add_adjacent_intervals
    (show IntervalIntegrable (production r A) volume 0 a from ⟨i _ _,i _ _⟩)
    (show IntervalIntegrable (production r A) volume a t from ⟨i _ _,i _ _⟩)
  rw [intervalIntegral.integral_of_le (show 0 ≤ a from le_max_left ..),
    intervalIntegral.integral_of_le l,intervalIntegral.integral_of_le p] at y
  rw [← m,← y,add_sub_cancel_left]
  refine (integral_mono_of_nonneg (ae_of_all _ z)
    (integrableOn_const (C:=volume.real A*b.P.rate) measure_Ioc_lt_top.ne)
    (ae_of_all _ g)).trans ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le l,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [show t-T ≤ a from le_max_right ..])
    ((z 0).trans (g 0))

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
