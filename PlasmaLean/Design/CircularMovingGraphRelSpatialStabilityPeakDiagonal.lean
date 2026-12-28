/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakLaw

/-! # One tolerance for all complete finite-level trajectories -/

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

theorem prefix_eq {T t : ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {p' : 0 ≤ t}
    {h : t ≤ T} {u : History T} {speed : ℝ≥0} (eq : t = T)
    (b : PathCap.Budget speed (E k p' (prefixHistory h u)) t X) :
    PathCap.Budget speed (E k p u) T X := by
  subst t
  exact b

def UniformWork (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) (e T : ℝ)
    (p : 0 ≤ T) (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (h : ∀ i, Measurable (rate i)) (speed : ℝ≥0) (X : ℝ) :=
  ∃ σ > 0, ∀ᶠ Λ in atTop, ∀ amp ∈ Icc (0:ℝ) σ, ∀ ε ∈ Ioc (0:ℝ) σ, ε ≤ 1 →
    ∀ k : MaxwellGroup.Kernel, k.UnitAt ε →
      ∀ r : StoppedRun v H x y e T p P P₀ R N Q L s Λ k h ε amp,
        r.time = T → PathCap.Budget speed (E k p r.u) T X

theorem WorkLaw.uniform (j : WorkLaw e T P P₀ N Q rate U₀ V₀ X)
    (w : Winding v H T U₀ V₀ D)
    (a₀ : Column.Shared x y P.A P₀) (hc : P.c = c) (ql : Q < L)
    (al : cutoff e P P₀ Q U₀ ≤ L) (dl : referenceCap e P.A P₀ D 10 P ≤ L)
    (pN : 0 ≤ P.A+T*N) (fl : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F)
    (p : 0 ≤ T) (R : ℝ)
    (h : ∀ i, Measurable (rate i)) (speed : ℝ≥0) (slow : speed < 1) :
    UniformWork v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi) h speed X := by
  by_contra ne
  let σ (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  let s := Sensors.radial _ pN F hi
  have bad (n : ℕ) : ∃ Λ : ℝ, (n:ℝ)+1 ≤ Λ ∧
      ∃ amp ∈ Icc (0:ℝ) (σ n), ∃ ε ∈ Ioc (0:ℝ) (σ n), ε ≤ 1 ∧
      ∃ k : MaxwellGroup.Kernel, k.UnitAt ε ∧
      ∃ r : StoppedRun v H x y e T p P P₀ R N Q L s Λ k h ε amp,
        r.time = T ∧ ¬ PathCap.Budget speed (E k p r.u) T X := by
    by_contra fail
    push Not at fail
    refine ne ⟨σ n,by unfold σ; positivity,?_⟩
    filter_upwards [eventually_ge_atTop ((n:ℝ)+1)] with Λ m
    exact fail Λ m
  choose Λ large amp small ε pos thin k unit r full spike using bad
  have top : Tendsto Λ atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (large n))
      tendsto_natCast_atTop_atTop
  have pl (n) : 0 < Λ n := lt_of_lt_of_le (by positivity) (large n)
  have t : Tendsto σ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have slim : Tendsto ε atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds t (fun n => (pos n).1.le) (fun n => (pos n).2)
  have decay : Tendsto amp atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds t (fun n => (small n).1) (fun n => (small n).2)
  obtain ⟨n,cost⟩ := (j w a₀ hc ql al dl fl r top pl unit slim thin
    (fun n => (pos n).1) slim decay
    (fun _ hs => Eventually.of_forall fun n => hs.le.trans_eq (full n).symm) speed slow).exists
  exact spike n (prefix_eq (full n) cost)

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
