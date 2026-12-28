/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksCompact

/-! # Instantaneous absolute currents for every prescribed resolution range -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.PlanarResponse.Opening

open Rel.Kernel Spatial


open MeteredRun

variable {τ β c ε P₀ R₀ N Q D L C Λ tol ρ γ η width U h B : ℝ} {κ : ℝ≥0}
    {w : Device τ β} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F}
    {α : Fin 6 → ℝ}

variable {A : ℝ → ℝ → ℝ}

/-- A single amplitude works for every strictly positive floor. The launch
tolerance and dilation threshold are chosen once the floor is known. -/
def ResolvedRanges (w : Device τ β) (ε width η γ : ℝ) : Prop :=
  ∀ {c : ℝ} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {par : Parameters} {P₀ R₀ N Q D L : ℝ} {d₀ : 0 ≤ par.A + 10*N}
    {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F} {α : Fin 6 → ℝ},
    Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α → ∀ h > (0:ℝ),
    ∃ d > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ d → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i / s^3) w.W C Λ tol, Readings r width η γ ∧
          ∀ u ∈ Icc h 1, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
            SI.light^2 * slabRate r z u t < η * |linkedSI w ε Λ|

theorem Protected.resolved (q : Protected w ε width η γ)
    (sh : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) (pη : 0 < η)
    (a : Sections.chargeThreshold ρ ε η (2 * instantCost snapshotCost κ ρ) < w.l) :
    ResolvedRanges w ε width η γ := by
  intro c x y par P₀ R₀ N Q D L d₀ F hi α prep h ph
  obtain ⟨δ,p,slabs⟩ := prep.simultaneous_rates sh pr ph
  obtain ⟨d,pd,v⟩ := q prep
  refine ⟨min d δ,lt_min pd p,?_⟩
  filter_upwards [v,slabs,eventually_gt_atTop (0:ℝ)] with Λ k b pl tol pt C r
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp pt
  refine ⟨k tol h₁ C r,?_⟩
  intro u hu z hz t ht
  exact (mul_le_mul_of_nonneg_left (b tol h₂ C r u hu z hz t ht) (sq_nonneg _)).trans_lt
    (Sections.charge_bound sh.1 pr prep.pe pl pη a)

end Conduction.PlanarResponse.Opening
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
