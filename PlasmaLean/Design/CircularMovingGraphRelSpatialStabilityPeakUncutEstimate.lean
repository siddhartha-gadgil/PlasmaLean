/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUncutTransfer

/-! # Angular-law and sensor independent estimates throughout a pulse -/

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


namespace Stability.Peak

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}


open PhaseData


variable {C₀ : ℝ} {α : Fin 6 → ℝ}

/-- At a fixed solver threshold the error constants and the lower
bound on the scale are independent of the angular law, the actual
instrument, the spatial radius, and the size of the launch error.
Only the kinetic singularity condition on the angular law is used. -/
theorem Preset.uncut_estimate (j : Preset x y P P₀ N Q)
    (w : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (bd : LaunchCap.Bounds v H C₀) (ch : Continuous H) (e : ℝ) (ql : Q < L) :
    ∃ K M Z : ℝ, 0 ≤ K ∧ 0 ≤ M ∧ 0 ≤ Z ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {R amp : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}, Sample.Singular L rate →
      ∀ r : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L s rate Λ amp,
        ∀ f, Traced r f → Both r f (K*Λ^3*amp^2+M*Λ^2) ∧
          ∀ t ∈ Icc (0:ℝ) 10,
            |released v Λ a.p P f t - target v x y t| ≤ deviation v Z K M amp Λ⁻¹ := by
  let F := max L (Rel.Collision.A+7000)
  have fl : L ≤ F := le_max_left ..
  have hi : Rel.Collision.A+7000 ≤ F := le_max_right ..
  have s₀ := j.settings ql fl hi
  obtain ⟨src⟩ := j.sources e F hi j.radial
  obtain ⟨D,pD,stable⟩ := pair w s₀ j.shared e
  obtain ⟨K,M,k,m,g⟩ := through bd s₀ j.shared e N pD
  refine ⟨K,M,eventFactor (Sensors.radial _ j.radial F hi) a.p P L,k,m,?_,?_⟩
  · unfold eventFactor
    positivity
  filter_upwards [g,eventually_gt_atTop 0] with Λ estimate pl R amp s rate sg r f tr
  obtain ⟨z⟩ := r.restore src (by norm_num) ql j.hQ fl
  have t := z.traces fl tr
  have b := (estimate _ (stable (z.complete fl tr) pl)).both s₀ j.shared j.radial ch sg pl t
  exact ⟨z.both fl tr b,b.release s₀ j.shared le_rfl j.radial pl t⟩

/-- Bounds for the actual launch use the same raw count and energy
integrals no matter which sensor was attached to the complete run. -/
theorem Preset.uncut_gain (j : Preset x y P P₀ N Q) (inner : (core v.R v.z).Nonempty)
    (ql : Q < L) (pl : 0 < Λ) (sm : tol ∈ Icc (0:ℝ) 0.001)
    {r : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L s rate Λ tol}
    (tr : Traced r u) (g : Yield v Λ tol a.p P u) :
    Absorbed Λ u (released v Λ a.p P u 10) := by
  let F := max L (Rel.Collision.A+7000)
  have fl : L ≤ F := le_max_left ..
  have hi : Rel.Collision.A+7000 ≤ F := le_max_right ..
  obtain ⟨src⟩ := j.sources e F hi j.radial
  obtain ⟨z⟩ := r.restore src (by norm_num) ql j.hQ fl
  exact g.absorbed inner (j.settings ql fl hi) j.shared pl (z.traces fl tr) sm

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
