/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationPatchCells
public import PlasmaLean.Design.CircularMovingGraphRelEveryLocal
public import PlasmaLean.Design.CircularMovingGraphRelPerturbCollar

/-! # Finite propagation for one fixed winding -/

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

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


abbrev scaledInner (v : TraceVacuum l j A₀ B₀ D₀ E₀) (Λ : ℝ) :=
  Dilation.back Λ ⁻¹' PhaseData.core v.R v.z

abbrev scaledOuter (v : TraceVacuum l j A₀ B₀ D₀ E₀) (Λ : ℝ) :=
  Dilation.back Λ ⁻¹' PhaseData.core v.S v.w

namespace CompleteRun

variable {pt : (0:ℝ) ≤ 10} (d : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)

theorem base_at_launch (n : ℕ) :
    ⇑(d.run n).base =ᵐ[ν] particles x y 1 (scaledInner v Λ) (scaledOuter v Λ) := by
  filter_upwards [(d.run n).nominal.2.1] with z h
  rw [particles]
  split
  · exact h.1 ‹_›
  split
  · exact h.2.1 ⟨‹_›,‹_›⟩
  exact h.2.2 ‹_›

theorem at_launch (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ) (n : ℕ) :
    ⇑(r.run n).w =ᵐ[ν] particles x y 1 (scaledInner v Λ) (scaledOuter v Λ) :=
  (r.run n).relative.zero_ae.trans (r.base_at_launch n)

/-- Only a unit collar around either pressure interface can be changed. -/
def LocalChange : Prop :=
  ∀ n, Perturb.Near (Perturb.collar v Λ) tol (d.run n).base (d.run n).w

theorem unchanged (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ) :
    r.LocalChange := by
  intro n
  rw [(r.run n).relative.zero]
  exact Perturb.Near.refl _ _ le_rfl

theorem initial_distance (start : d.LocalChange)
    (clear : closedBall b 13 ⊆ Dilation.back Λ ⁻¹' away v)
    (hit : ∀ z : Phase, z.1 ∈ ball b 12 →
      particles x y 1 (scaledInner v Λ) (scaledOuter v Λ) z = value Y 0 z.2) (n : ℕ) :
    phaseDistance 0 b 12 (d.run n).w Y 0 = 0 := by
  rw [phaseDistance_eq,zero_add]
  apply integral_eq_zero_of_ae
  filter_upwards [((start n).ball clear).trans (ae_restrict_of_ae (d.base_at_launch n)),
    ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ)] with z h a
  simp [h,hit z a.1]

/-- No choice of the dilation is made after taking the thin-kernel limit. -/
theorem agreement (start : d.LocalChange)
    (g : Every.Traces a.p P masses (charges e) rate 10 L (Λ*R+10) (P.A+10*N)
      d.g (d.run 0).w (d.run 0).u₀ (H ∘ Dilation.back Λ) d.J u)
    (ch : Continuous H) (sg : Sample.Singular L rate)
    (pm : 0 ≤ P.A+10*N) (r : ReferenceCell a s P 10 L Y V') (cv : Continuous V')
    (m : 0 ≤ M) (bd : ∀ t ∈ Icc 0 10, ∀ z, value Y t z ∈ Icc 0 M)
    (hit : ∀ z : Phase, z.1 ∈ ball b 12 →
      particles x y 1 (scaledInner v Λ) (scaledOuter v Λ) z = value Y 0 z.2)
    (clear : closedBall b 13 ⊆ Dilation.back Λ ⁻¹' away v) :
    ∀ t ∈ Icc 0 10, ∀ᵐ w ∂volume.restrict (ball b 1), u t w = V' t := by
  have a : ∀ᶠ n in atTop, closedBall (0+b) (12+d.ε n) ⊆ Dilation.back Λ ⁻¹' away v := by
    rw [zero_add]
    exact Eventually.of_forall fun n => (closedBall_subset_closedBall
      (show 12+d.ε n ≤ 13 by linarith [d.le n])).trans clear
  have init : Tendsto (fun n => phaseDistance 0 b 12 (d.run n).w Y 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (d.initial_distance start clear hit n).symm
  obtain ⟨Z,lim,close⟩ := StoppedRun.exterior_cone (amp:=fun _ => tol) (Λ:=fun _ => Λ) (b:=fun _ => 0)
    (J:=12) (d:=1) d.run r (by norm_num) le_rfl (d.full.mono fun _ h => h.ge)
    (by norm_num) zero_le_one d.unit d.pos d.thin d.pos a init
  have h : Continuous (H ∘ Dilation.back Λ) := ch.comp (by unfold Dilation.back; fun_prop)
  exact Every.local_eq g d.whole pm h.measurable
    ((h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    d.meas sg b cv (d.patch_cells g r m bd lim (close.mono fun _ hi t ht => (hi t ht).1))

end CompleteRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
