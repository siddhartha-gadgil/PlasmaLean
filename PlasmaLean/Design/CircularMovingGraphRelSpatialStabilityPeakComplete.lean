/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakDiagonal
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPulse

/-! # Uniform work support in the completed pulse and its perturbations -/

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

variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C S : ℝ} {I O : Set Space} {y₀ w : Space} {c₀ : Coordinates}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : SpaceSlots} {α : Fin 6 → ℝ}

variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}


namespace Stability.Peak

open SheetRun Pulse.Retarded.Timelike

variable {U₀ Y₀ : ℝ} {d : Space}

open Pulse.Retarded
open Rel.Transfer.Sensors (shift)

variable {X V₀ : ℝ}

/-- The self-consistent speed is chosen using the physical support radius,
not the auxiliary cutoff L. The latter is allowed to vary with the winding. -/
theorem WorkLaw.complete (j : WorkLaw e T P P₀ N Q rate U₀ V₀ X)
    (w : Winding v H T U₀ V₀ D)
    (a₀ : Column.Shared x y P.A P₀) (hc : P.c = c) (ql : Q < L)
    (al : cutoff e P P₀ Q U₀ ≤ L) (dl : referenceCap e P.A P₀ D 10 P ≤ L)
    (pN : 0 ≤ P.A+T*N) (fl : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F)
    (p : 0 ≤ T) (R : ℝ)
    (h : ∀ i, Measurable (rate i)) :
    ∃ σ > 0, ∀ᶠ Λ in atTop, ∀ amp ∈ Icc (0:ℝ) σ, ∀ r :
      CompleteRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi) rate Λ amp,
      Works r X := by
  obtain ⟨speed,slow,cover⟩ := PathCap.subluminal masses_pos (physical e P₀ Q X + 1)
  obtain ⟨σ,ps,bound⟩ := j.uniform w a₀ hc ql al dl pN fl hi p R h speed slow
  refine ⟨σ,ps,?_⟩
  filter_upwards [bound] with Λ l amp small r
  refine ⟨speed,slow,cover,?_⟩
  have tend := r.sample.mono.tendsto_atTop
  filter_upwards [tend.eventually r.full,(r.thin.comp tend).eventually (gt_mem_nhds ps)]
    with n full thin
  exact l amp small (r.ε (r.z n)) ⟨r.pos _,le_of_lt thin⟩ (r.le _) (r.k _)
    (r.unit _) (r.run _) full

theorem WorkLaw.late (j : WorkLaw e T P P₀ N Q rate U₀ V₀ X)
    (w : Winding v H T U₀ V₀ D)
    (a₀ : Column.Shared x y P.A P₀) (hc : P.c = c) (ql : Q < L)
    (al : cutoff e P P₀ Q U₀ ≤ L) (dl : referenceCap e P.A P₀ D 10 P ≤ L)
    (pN : 0 ≤ P.A+T*N) (fl : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F)
    (p : 0 ≤ T) (R : ℝ)
    (h : ∀ i, Measurable (rate i)) :
    ∃ σ > 0, ∀ᶠ Λ in atTop, ∀ amp ∈ Icc (0:ℝ) σ, ∀ r :
      CompleteRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi) rate Λ amp,
      Late r (physical e P₀ Q X) := by
  obtain ⟨σ,ps,bound⟩ := j.complete w a₀ hc ql al dl pN fl hi p R h
  exact ⟨σ,ps,bound.mono (fun _ h _ sm r => (h _ sm r).late)⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
