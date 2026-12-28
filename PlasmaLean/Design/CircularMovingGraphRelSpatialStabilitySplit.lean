/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRobust

/-! # The launch isotope split underlying the exact ledger -/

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

open Rel.Transfer

/-- Equal total charge does not force an equal split between the
two fuel isotopes. We parametrize their shares by a signed offset. -/
def Split (δ : ℝ) (v : Cell) : Prop :=
  rawCount v 0 = ((1+δ)/2) * rawCount v 2 ∧
  rawCount v 1 = ((1-δ)/2) * rawCount v 2

theorem reference_split {n : ℝ} (z : Rel.Kernel.Zone a c n) :
    Split 0 ((inventory z).cell 0) := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have l : Measurements z ((inventory z).cell 0) 0 := (inventory z).test h
  unfold Split
  rw [l.electron h,l.number,l.number]
  change n * (z.deuterons 0).real univ = _ ∧ n * (z.tritons 0).real univ = _
  rw [(z.particle_counts h).1,(z.particle_counts h).2.1,z.s.zb]
  constructor <;> ring

theorem split_zero (δ : ℝ) : Split δ 0 := by
  have b (i) : rawCount 0 i = 0 :=
    integral_eq_zero_of_ae (species_ae (Lp.coeFn_zero ℝ 1 Species.μ) _)
  rw [Split,b,b,b,mul_zero,mul_zero]
  exact ⟨rfl,rfl⟩

/-- The unperturbed launch consists of equal fuel shares everywhere. -/
theorem initial_split {w : Total} {u₀ : MaxwellGroup.State}
    (h : Initialized v H x y e 1 M P₀ R Λ w u₀) :
    ∀ᵐ z, Split 0 (atPoint w z) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top w,
    Measure.ae_ae_of_ae_prod h.2.1] with z k b
  by_cases a : z ∈ scaledInner v Λ
  · suffices l : atPoint w z = (inventory x).cell 0 by
      rw [l]
      exact reference_split _
    rw [Column.Inventory.initial _ e (by norm_num)]
    apply Lp.ext
    refine EventuallyEq.trans k (EventuallyEq.trans ?_ (seedCell_ae _).symm)
    exact b.mono fun _ j => j.1 a
  by_cases d : z ∈ scaledOuter v Λ
  · suffices l : atPoint w z = (inventory y).cell 0 by
      rw [l]
      exact reference_split _
    rw [Column.Inventory.initial _ e (by norm_num)]
    apply Lp.ext
    refine EventuallyEq.trans k (EventuallyEq.trans ?_ (seedCell_ae _).symm)
    exact b.mono fun _ j => by simpa only [one_mul,initialSeed] using j.2.1 ⟨d,a⟩
  suffices l : atPoint w z = 0 by rw [l]; exact split_zero _
  apply Lp.ext
  refine EventuallyEq.trans k (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 1 Species.μ).symm)
  exact b.mono fun _ j => j.2.2 d

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
