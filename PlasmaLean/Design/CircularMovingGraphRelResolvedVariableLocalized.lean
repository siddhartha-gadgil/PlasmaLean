/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableCut

/-! # First contact for finite-regularity spatial detectors -/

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
open MeasureTheory.Measure
open Gross Gross.Tree Gross.Transition
namespace Maximal.Spatial
open Orbit.Magnetic
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t ε : ℝ}
variable {u v : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}
variable {g : Gross.Tree.Kinetic.State → ℝ} {φ ψ : Space → ℝ}

/-- The spatial factors of a barrier may be C¹. No restriction on the
angular collision frequency beyond the weak kinetic law is needed. -/
theorem localized (d : Cuts.Regular D) (p : Gross.Tree.Kinetic.Process D y i P)
    (h : u ∈ wide y i) (pa : 0 < a) {E : Set Book}
    (j : ∀ᵐ z ∂P, z ∈ E →
      ∃ t ∈ Icc (z first).1 (z last).1 ∩ I, u.1 (travel z t) ≤ a) :
    P.real E ≤ (incoming D y i 0 10).real {s | u.1 s < 4*a} +
      ∫ s, collarCost y i u a s ∂occupied D y i 0 10 := by
  have := p.finite
  have := incoming_finite d y i 0 10
  have cp := Kinetic.compact d y i 0 10
  obtain ⟨R,b⟩ := cp.exists_bound_of_continuousOn (regularity d h).1.continuousOn
  have s := incoming_inside d y i (by norm_num : (0:ℝ) ≤ 10)
  have c := Window.cut_smooth a
  have f : Integrable (fun s => Window.cut a (u.1 s)) (incoming D y i 0 10) :=
    compact_int cp s (c.continuous.comp (regularity d h).1)
  apply close (z:=2*(incoming D y i 0 10).real univ +
    ∫ s, variation y i u s ∂occupied D y i 0 10)
  intro ε e
  obtain ⟨q,k⟩ := near (le_max_left 1 R) e c
  let w := Jet.compose (frequency y i) u q
  have l : w ∈ wide y i := (closed y i).chain h q
  have g (x) (m : x ∈ chamber D y i 0 10) :
      Window.cut a (u.1 x) ≤ w.1 x ∧ w.1 x ≤ Window.cut a (u.1 x)+2*ε ∧
      max (w.2.1 x) 0 ≤ collarCost y i u a x + ε * variation y i u x := by
    have r := (Real.norm_eq_abs _).symm.trans_le ((b x m).trans (le_max_right 1 R))
    obtain ⟨p,z,F,G⟩ := k _ (abs_le.mp r)
    exact ⟨p,z,(excess e.le F G).trans (add_le_add (chain_bound y i u pa x) le_rfl)⟩
  have a₀ := inequality d p l (fun x m =>
    (Window.cut_range _ _).1.trans (g x m).1) one_pos
  rw [mul_one] at a₀
  have a₁ : P.real E ≤ P.real (hit w.1 1) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [p.histories,j] with z o j e
    obtain ⟨t,m,v⟩ := j e
    exact ⟨t,m,(Window.cut_one pa v).ge.trans (g _ (o.2.2.2.2.2.1 t m.2)).1⟩
  refine a₁.trans (a₀.trans ?_)
  have h₁ := integral_mono_ae (compact_int cp s (regularity d l).1)
    (f.add (integrable_const (2*ε))) (s.mono fun x i => (g x i).2.1)
  have j := cost_integrable d h a
  have k := (variation_integrable d h).const_mul ε
  have h₂ := integral_mono_ae (regularity d l).2.2.pos_part (j.add k)
    ((occupied_inside d y i 0 10).mono fun x i => (g x i).2.2)
  simp only [Pi.add_apply] at h₁ h₂
  rw [integral_add f (integrable_const _),integral_const,smul_eq_mul] at h₁
  rw [integral_add j k,integral_const_mul] at h₂
  linarith only [h₁,h₂,incoming_bound d h pa]

end Maximal.Spatial

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
