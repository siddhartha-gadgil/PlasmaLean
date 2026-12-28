/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapStopSample
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyComparison

/-! # Translated kinetic tests for stopped winding runs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}

variable {d : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {S C₀ : ℝ}
open Rel.Kernel.Local.Reaction (centered)
open Average (Spacetime)
open Pulse.Discrepancy (Law)
open Pulse.Discrepancy.Comparison (Tests start values)

variable (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) (Λ n) (k n) h (δ n) (amp n))
    {center : ℕ → Space} {U : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {A C : ℝ}

/-- The common observation radius includes the entire stopped momentum ball.
This is the radius inequality retained in the construction of the runs. -/
theorem StoppedRun.comparison (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f)
    S L C center (Sensors.radial _ d F hi) P U z g)
    (pd : ∀ n, 0 < δ n) (fl : L ≤ F) (pa : 0 ≤ A) (n : ℕ) (le : A ≤ (r (z n)).time) :
    ∃ G, Law A L (Sensors.radial _ d F hi) P a.p (fun i => centered U center z i n) G ∧
      Tests A masses (charges e) rate (δ (z n)) (start (center (z n)) (r (z n)).w)
        (fun i => centered U center z i n) G
        (values (k (z n)) (r (z n)).pos.le (prefixHistory (r (z n)).le (r (z n)).u)
          (r (z n)).D (center (z n))) := by
  have b : P.A + A*N ≤ P.A + T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (le.trans (r (z n)).le)
      (r (z n)).source.safe.growth) _
  exact Pulse.Discrepancy.Comparison.actual (L:=L) (F:=fun i => U i (z n))
    (r (z n)).pulse (pd (z n)) pa le b le_rfl (fun i => w.meas i (z n))
    (fun i => w.represents i (z n))
    (fun t ht => (r (z n)).support t (Icc_subset_Icc_right le ht)) rfl
    (fun p hp => Rel.Transfer.Window.outer_plateau _ d F p
      ((mem_closedBall_zero_iff.mp hp).trans fl)) (center (z n))

theorem StoppedRun.eventually_comparison (w : Pulse.Sample (fun n => (r n).time)
    (fun n => (r n).f) S L C center (Sensors.radial _ d F hi) P U z g)
    (pd : ∀ n, 0 < δ n) (fl : L ≤ F) (pa : 0 ≤ A) (lt : A < S) :
    ∀ᶠ n in atTop, A ≤ (r (z n)).time ∧
      ∃ G, Law A L (Sensors.radial _ d F hi) P a.p (fun i => centered U center z i n) G ∧
        Tests A masses (charges e) rate (δ (z n)) (start (center (z n)) (r (z n)).w)
          (fun i => centered U center z i n) G
          (values (k (z n)) (r (z n)).pos.le (prefixHistory (r (z n)).le (r (z n)).u)
            (r (z n)).D (center (z n))) := by
  filter_upwards [w.mono.tendsto_atTop.eventually (w.reach A lt)] with n hn
  exact ⟨hn,StoppedRun.comparison r w pd fl pa n hn⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
