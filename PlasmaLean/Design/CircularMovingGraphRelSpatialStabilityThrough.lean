/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRegion

/-! # Cubic perturbation term and quadratic interface term -/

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

open MeteredRun PhaseData

/-- Control in both complete pressure regions. -/
def Through (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol) (B : ℝ) : Prop :=
  Squared r (inventory x).profile (scaledInner v Λ) B ∧
  Squared r (inventory y).profile (scaledOuter v Λ \ scaledInner v Λ) B

/-- The two error coefficients are chosen before the scale and
perturbation. The terminal Maxwell bound uses the closed time interval. -/
theorem through {C : ℝ} (bd : LaunchCap.Bounds v H C)
    (p : Settings s P M P' L c) (h : Column.Shared x y M P') (e N : ℝ)
    {D : ℝ} (pD : 0 ≤ D) :
    ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {tol P₀ R Q : ℝ} {rate : Fin 6 → ℝ → ℝ} {pt : (0:ℝ) ≤ 10}
      (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol),
      Pair r (D*tol^2) → Through r (K*Λ^3*tol^2 + M*Λ^2) := by
  obtain ⟨B₁,p₁,h₁⟩ := region (x:=x) (y:=y) bd (p.ref h.inner le_rfl) e N
  obtain ⟨B₂,p₂,h₂⟩ := region (x:=x) (y:=y) bd (p.ref h.outer le_rfl) e N
  obtain ⟨K,U,pk,pu,w⟩ := geometry v
  refine ⟨K*D,U*max B₁ B₂,mul_nonneg pk pD,mul_nonneg pu (le_max_of_le_left p₁),?_⟩
  filter_upwards [w] with Λ hw
  obtain ⟨pl,hk,hu⟩ := hw
  intro tol P₀ R Q rate pt r pair
  have m : Measurable (Dilation.back Λ) := by unfold Dilation.back; fun_prop
  have mi := (Cuts.regular_core v.dom.inner v.dom.ci).op.measurableSet.preimage m
  have mo := (Cuts.regular_core v.dom.outer v.dom.co).op.measurableSet.preimage m
  have a : 0 ≤ D*tol^2 := mul_nonneg pD (sq_nonneg _)
  have bound {B : ℝ} (q : 0 ≤ B) (l : B ≤ max B₁ B₂) :
      packing (scaledOuter v Λ) * (D*tol^2) + packing (collar v Λ 14) * B ≤
        K*D*Λ^3*tol^2 + U*max B₁ B₂*Λ^2 := by
    refine (add_le_add (mul_le_mul_of_nonneg_right hk a)
      (mul_le_mul hu l q (mul_nonneg pu (sq_nonneg _)))).trans_eq ?_
    ring
  have small {b : Space} : ball b 1 ⊆ ball b 12 := ball_subset_ball (by norm_num)
  constructor
  · refine (h₁ r pl a mi (preimage_mono v.dom.nested) ?_).mono (bound p₁ (le_max_left ..))
    intro b hb
    obtain ⟨f,g⟩ := collar_iff.mp hb.2
    exact ⟨fun z hz => (CompleteRun.same_side f z (small hz)).mpr hb.1,(pair b f g).1 hb.1⟩
  refine (h₂ r pl a (mo.diff mi) sdiff_subset ?_).mono (bound p₂ (le_max_right ..))
  intro b hb
  obtain ⟨f,g⟩ := collar_iff.mp hb.2
  refine ⟨?_,(pair b f g).2 hb.1.2 hb.1.1⟩
  intro z hz
  exact ⟨(CompleteRun.same_side g z (small hz)).mpr hb.1.1,
    fun hz' => hb.1.2 ((CompleteRun.same_side f z (small hz)).mp hz')⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
