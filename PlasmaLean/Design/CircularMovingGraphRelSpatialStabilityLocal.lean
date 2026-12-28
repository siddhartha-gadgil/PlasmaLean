/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPhase

/-! # A causal L² perturbation estimate in a homogeneous part of the winding -/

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

/-- Squared field error at every time and squared phase error on each
species at almost every time. The static coil field cancels in the
first expression. The second uses the complete momentum support. -/
structure Bounded (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (Y : Pulse.Exterior.Profile) (b : Space) (d B : ℝ) : Prop where
  field : ∀ t ∈ Icc (0:ℝ) 10, ‖localization b d (Stability.field r t - (r.run 0).u₀)‖^2 ≤ B
  phase : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ i : Fin 6,
    (∫ x in ball b d, ∫ p, (r.g i (WithLp.toLp 2 (t,x)) p - Y i (t,p))^2 ∂Average.ν L) ≤ B

/-- Enlarging the bound retains both conclusions. -/
theorem Bounded.mono {A B : ℝ} (h : Bounded r Y b d A) (e : A ≤ B) :
    Bounded r Y b d B :=
  ⟨fun _ a => (h.field _ a).trans e,h.phase.mono fun _ k i => (k i).trans e⟩

/-- Nonlinear relative stability with one coefficient for all spatial
scales. This compares every complete run with the same local reference
pulse. It makes no assertion about other weak solutions. -/
theorem bulk (ref : ReferenceCell a s P 10 L Y V') (e : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {tol Λ P₀ R N Q d J : ℝ} {b : Space}
      {rate : Fin 6 → ℝ → ℝ} {pt : (0:ℝ) ≤ 10}
      (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol),
      0 ≤ d → d+10 < J →
      (∀ z : Phase, z.1 ∈ ball b J →
        particles x y 1 (scaledInner v Λ) (scaledOuter v Λ) z = value Y 0 z.2) →
      closedBall b (J+1) ⊆ Dilation.back Λ ⁻¹' away v →
      Bounded r Y b d (C * volume.real (ball b J) * tol^2) := by
  obtain ⟨C,hC,k⟩ := regularized (v:=v) (x:=x) (y:=y) (H:=H) ref e
  refine ⟨C,hC,?_⟩
  intro tol Λ P₀ R N Q d J b rate pt r pd room hit clear
  obtain ⟨Z,lim,est⟩ := k r pd room hit clear
  exact ⟨field_bound lim est,ae_all_iff.mpr (phase_bound ref lim
    (mul_nonneg (mul_nonneg hC ENNReal.toReal_nonneg) (sq_nonneg _)) est)⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
