/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRecord

/-! # Protected interiors for an otherwise unrestricted neutral perturbation -/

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


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

/-- The launch is fixed inside a single past domain, with the
neutral perturbation allowed to vary everywhere else. -/
def Protected (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (b : Space) : Prop :=
  ∀ n, ∀ᵐ z ∂ν, z.1 ∈ ball b 12 → (r.run n).w z = (r.run n).base z

theorem Protected.initial (start : Protected r b)
    (hit : ∀ z : Phase, z.1 ∈ ball b 12 →
      particles x y 1 (scaledInner v Λ) (scaledOuter v Λ) z = value Y 0 z.2) (n : ℕ) :
    phaseDistance 0 b 12 (r.run n).w Y 0 = 0 := by
  rw [phaseDistance_eq,zero_add]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae (start n),ae_restrict_of_ae (r.base_at_launch n),
    ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ)] with z h a f
  simp [h f.1,a,hit z f.1]

/-- An unperturbed launch on the past domain suffices for exact
agreement throughout the unit ball for the entire ten-second pulse. -/
theorem Protected.agreement (start : Protected r b)
    (g : Traced r u)
    (ch : Continuous H) (sg : Sample.Singular L rate)
    (pm : 0 ≤ P.A+10*N) (ref : ReferenceCell a s P 10 L Y V') (cv : Continuous V')
    (m : 0 ≤ M) (bd : ∀ t ∈ Icc 0 10, ∀ z, value Y t z ∈ Icc 0 M)
    (hit : ∀ z : Phase, z.1 ∈ ball b 12 →
      particles x y 1 (scaledInner v Λ) (scaledOuter v Λ) z = value Y 0 z.2)
    (clear : closedBall b 13 ⊆ Dilation.back Λ ⁻¹' away v) :
    ∀ t ∈ Icc 0 10, ∀ᵐ w ∂volume.restrict (ball b 1), u t w = V' t := by
  have a : ∀ᶠ n in atTop, closedBall (0+b) (12+r.ε n) ⊆ Dilation.back Λ ⁻¹' away v := by
    rw [zero_add]
    exact Eventually.of_forall fun n => (closedBall_subset_closedBall
      (show 12+r.ε n ≤ 13 by linarith [r.le n])).trans clear
  have init : Tendsto (fun n => phaseDistance 0 b 12 (r.run n).w Y 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (start.initial hit n).symm
  obtain ⟨Z,lim,close⟩ := StoppedRun.exterior_cone (amp:=fun _ => tol) (Λ:=fun _ => Λ) (b:=fun _ => 0)
    (J:=12) (d:=1) r.run ref (by norm_num) le_rfl (r.full.mono fun _ h => h.ge)
    (by norm_num) zero_le_one r.unit r.pos r.thin r.pos a init
  have h : Continuous (H ∘ Dilation.back Λ) := ch.comp (by unfold Dilation.back; fun_prop)
  exact Every.local_eq g r.whole pm h.measurable
    ((h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    r.meas sg b cv (r.patch_cells g ref m bd lim (close.mono fun _ hi t ht => (hi t ht).1))

/-- A check on the original pair of launches suffices for the whole
regularizing sequence. -/
theorem protected_of_launch {w w' : Total} {u₀ : MaxwellGroup.State}
    (init : Initialized v H x y e 1 M P₀ R Λ w u₀)
    (l : ∀ n, (r.run n).w = w')
    (fixed : ∀ᵐ z ∂ν, z.1 ∈ ball b 12 → w' z = w z) :
    Protected r b := by
  intro n
  rw [l]
  filter_upwards [fixed,init.2.1,(r.run n).nominal.2.1] with z j k m h
  rw [j h]
  by_cases i : z.1 ∈ scaledInner v Λ
  · exact (k.1 i).trans (m.1 i).symm
  by_cases o : z.1 ∈ scaledOuter v Λ
  · exact (k.2.1 ⟨o,i⟩).trans (m.2.1 ⟨o,i⟩).symm
  exact (k.2.2 o).trans (m.2.2 o).symm

theorem Protected.center (start : Protected r b) (g : Traced r u)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (sg : Sample.Singular L rate) (pl : 0 < Λ)
    (pm : 0 ≤ P.A+10*N) (s₀ : Settings s P M P' L c) (h : Column.Shared x y M P')
    (a : b ∉ cthickening 13 (frontier (scaledInner v Λ)))
    (d : b ∉ cthickening 13 (frontier (scaledOuter v Λ))) (q : b ∈ scaledInner v Λ) :
    ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ w ∂volume.restrict (ball b 1), u t w = (inventory x).cell t := by
  have si : ball b 12 ⊆ scaledInner v Λ := fun w hw => (CompleteRun.same_side a w hw).mpr q
  exact start.agreement g ch sg pm (s₀.ref h.inner le_rfl) (inventory x).continuous
    h.start.le h.inner.density (inner_start _ si) (CompleteRun.shield wall pl a d)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
