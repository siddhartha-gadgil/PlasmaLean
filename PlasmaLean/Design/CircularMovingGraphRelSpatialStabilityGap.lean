/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySection

/-! # A common nonnegative comparison function on the physical vessel -/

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

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}

/-- The comparison function equals the full momentum discrepancy
inside each occupied zone and one on the omitted exterior collar. -/
def gap (v : TraceVacuum l j A₀ B₀ D₀ E₀) (Λ : ℝ)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (u : ℝ → Space → Cell) (t : ℝ) (z : Space) :=
  sectionGap u (inventory x).cell (scaledInner v Λ) t z +
    sectionGap u (inventory y).cell (scaledOuter v Λ \ scaledInner v Λ) t z +
    (scaledOuter v (SI.light*Λ))ᶜ.indicator (fun _ => (1:ℝ)) z

theorem gap_nonneg (z : Space) : 0 ≤ gap v Λ x y u t z := by
  unfold gap sectionGap
  exact add_nonneg (add_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)
    (indicator_nonneg (fun _ _ => norm_nonneg _) _)) (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem gap_values (z : Space) :
    (z ∈ scaledInner v (SI.light*Λ) →
      gap v Λ x y u t z = ‖Operation.restore u t z - (inventory x).cell t‖) ∧
    (z ∉ scaledInner v (SI.light*Λ) → z ∈ scaledOuter v (SI.light*Λ) →
      gap v Λ x y u t z = ‖Operation.restore u t z - (inventory y).cell t‖) ∧
    (z ∉ scaledOuter v (SI.light*Λ) → gap v Λ x y u t z = 1) := by
  have i : z ∈ scaledInner v (SI.light*Λ) ↔ SI.light⁻¹ • z ∈ scaledInner v Λ := by
    rw [show scaledInner v (SI.light*Λ) = Dilation.back SI.light ⁻¹' scaledInner v Λ from
      (CompleteRun.scale_preimage _ _).symm]
    rfl
  have o : z ∈ scaledOuter v (SI.light*Λ) ↔ SI.light⁻¹ • z ∈ scaledOuter v Λ := by
    rw [show scaledOuter v (SI.light*Λ) = Dilation.back SI.light ⁻¹' scaledOuter v Λ from
      (CompleteRun.scale_preimage _ _).symm]
    rfl
  have sub : scaledInner v (SI.light*Λ) ⊆ scaledOuter v (SI.light*Λ) := preimage_mono v.dom.nested
  refine ⟨fun k => ?_,fun j k => ?_,fun k => ?_⟩
  · simp [gap,sectionGap,Operation.restore,i.mp k,sub k]
  · simp [gap,sectionGap,Operation.restore,mt i.mpr j,o.mp k,k]
  simp [gap,sectionGap,mt o.mpr k,mt i.mpr (mt (@sub z) k),k]

/-- An integrated SI bound, with one tolerance for every time. -/
def Small (q : Survey v W B d D Λ) (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (u : ℝ → Space → Cell) (δ : ℝ) :=
  ∀ t ∈ Retain.I, IntegrableOn (gap v Λ x y u t) q.E ∧
    (∫ z in q.E, gap v Λ x y u t z) ≤ (SI.light*Λ)^3*δ

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
