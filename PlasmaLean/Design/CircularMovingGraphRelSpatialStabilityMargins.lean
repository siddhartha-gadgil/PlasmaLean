/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDiagnostics

/-! # Combining measured profile and inventory margins -/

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


/-- The measured opening is sufficient for the original performance
target when the local inventory margins hold on every positive cut. -/
theorem Powers.errors {ha : a.Sharp} (h : Powers q x y l')
    (j : ProfileMargins q.tested.cuts.geometry (x.reference ha) (y.reference ha) l')
    (k : ∀ z ∈ Ioc (0:ℝ) 1, Inventories q l' (x.reference ha) (y.reference ha) z) :
    Retain.SpatialErrors q.tested.cuts.geometry (x.reference ha) (y.reference ha) q.ρ l' := by
  refine ⟨q.tested.cuts.occupied_mem,fun z hz => (k z hz).heat,fun z hz => (k z hz).numbers,
    j.density,j.core,j.edge,?_,h.dep⟩
  intro t ht
  refine le_trans (sub_le_sub_left ?_ _) (h.birth t ht)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) Burn.Operating.joule.le)
    (Retain.design_count_pos q.tested.cuts.geometry q.ρ_pos).le

variable {θ : ℝ} {ha : a.Sharp}

/-- No guard enters the profile margins or the power reserves. -/
structure Diagnosed (q : Survey v W B d D Λ) (θ : ℝ)
    (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (ha : a.Sharp) (h : PulseHistory 10) : Prop extends Budgeted q θ r ha h where
  profiles : ProfileMargins q.tested.cuts.geometry (x.reference ha) (y.reference ha) h
  performance : Guard q θ r →
    FinitePulsePerformance (Retain.spatialTarget q.tested.cuts.geometry) h

theorem Budgeted.diagnosed (j : Budgeted q θ r ha l')
    (h : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l')
    (th : Spatial.Thermal σ a.p P u) (size : σ.maxCount ≤ F)
    (b : Bands q x y u F) (p : tol ≤ 0.021) :
    Diagnosed q θ r ha l' := by
  have w := b.diagnostics th size h ha
  exact ⟨j,w,fun g => h.performance p (j.powers.errors w fun z hz => j.cuts z hz (.inr g))⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
