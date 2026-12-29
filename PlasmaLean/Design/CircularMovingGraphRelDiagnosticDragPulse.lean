/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragContrast

/-! # Realizable calibration and the strict comparison with a physical pulse -/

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

variable {τ b c Λ k t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {D : Set Space}
    {E F : Space → Draw → ℝ → ℝ}

open scoped Classical in
def ideal (d : Device τ b) (Λ k t : ℝ) (i o : Regime (t/k)) (v : Space) :=
  if v ∈ central d Λ k then fun x => energy i.slowing i.critical (birthK d.a x)
  else fun x => energy o.slowing o.critical (birthK d.a x)

theorem ideal_survey (i o : Regime (t/k)) :
    Survey d Λ k t D i o (ideal d Λ k t i o) c := by
  classical
  have e (r : Regime (t/k)) := perfect (μ:=marks d.a c) (τ:=r.slowing)
    (c:=r.critical) (t:=t/k) (measurable_birthK (a:=d.a))
  refine ⟨?_, ae_of_all _ fun v h => ?_,ae_of_all _ fun v h => ?_⟩
  · have j : Measurable (fun p : (Space × Draw) × ℝ => (p.1.2,p.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have ma : MeasurableSet {p : (Space × Draw) × ℝ | p.1.1 ∈ central d Λ k} :=
      measurable_central.preimage measurable_fst.fst
    unfold Resolved ideal
    simp only [ite_apply]
    have k (r : Regime (t/k)) : Measurable (fun p : (Space × Draw) × ℝ =>
        energy r.slowing r.critical (birthK d.a p.1.2) p.2) := by
      change Measurable (Function.uncurry (fun x => energy r.slowing r.critical (birthK d.a x))
        ∘ (fun p : (Space × Draw) × ℝ => (p.1.2,p.2)))
      exact (e r).joint.comp j
    exact Measurable.ite ma (k i) (k o)
  · rw [ideal,ite_eq_left h]
    exact e i
  rw [ideal,ite_eq_right h]
  exact e o

variable {a ρ H h δ e Bmax η minD Z G : ℝ} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw}

/-- This comparison uses the protected pulse as a prescribed source.
The remaining fields are not recomputed with continuous slowing. -/
theorem drag_contrast (s : Whole w ρ H h δ e Bmax η minD Z G)
    (m : MeasurableSet D) (sub : D ⊆ shielded d w.Λ (a^2)) (pos : 0 < volume.real D)
    {i o : Regime (t/a^2)}
    (hi : Survey d w.Λ (a^2) t D i o E c) (lo : Survey d w.Λ (a^2) t D i o F c)
    {h₀ l₀ b₀ : ℝ} (cal : 0 < b₀)
    (r : Relative 0.07 (b₀ * ∫ v in D, field d x y w.Λ (a^2) t 350 F v) l₀)
    (q : Relative 0.07 (b₀ * ∫ v in D, field d x y w.Λ (a^2) t 1500 E v) h₀) :
    (∀ u ∈ Icc 0 t, ∀ᵐ v ∂volume.restrict D, marginal d x y w.Λ (a^2) t u v =
      production (a^2) d.a.p w.P (ReactionLaw.distribution (a^2) w.run.cells (t-u) v)) ∧
    1.180 * h₀ < l₀ := by
  have p := pow_pos s.exterior.protected_pulse.scale 2
  refine ⟨?_, ((field_gap (x:=x) (y:=y) p pos hi lo).scale cal).measured r q⟩
  intro u hu
  apply source_marginal s m sub
  exact ⟨sub_nonneg.mpr hu.2,(sub_le_self _ hu.1).trans
    ((div_le_iff₀ p).mp i.interval.2 |>.trans_eq (mul_comm _ _))⟩

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
