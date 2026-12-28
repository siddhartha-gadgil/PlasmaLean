/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyHighScan
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailField
public import PlasmaLean.Design.CircularMovingGraphRelColumnLaunchCommonStop

/-! # Field bounds independent of the momentum stop on every strict prefix -/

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

open SheetRun

open Pulse.Retarded Pulse.Retarded.Tail


open Rel.Transfer.Sensors (shift)

def Prior (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) (e T : ℝ)
    (p : 0 ≤ T) (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (h : ∀ i, Measurable (rate i)) (C₀ X : ℝ) :=
  ∀ {Λ δ ε amp : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n)),
    Tendsto Λ atTop atTop → (∀ n, 0 < Λ n) → (∀ n, (k n).UnitAt (ε n)) →
    Tendsto ε atTop (𝓝 0) → (∀ n, ε n ≤ 1) →
    (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) → Tendsto amp atTop (𝓝 0) →
    ∀ S ≤ T, (∀ t < S, ∀ᶠ n in atTop, t ≤ (r n).time) →
    ∀ τ ∈ Ioo 0 S, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      size (k n) (r n).pos.le (prefixHistory (r n).le (r n).u) C₀ t ≤ X

/-- The field bound is chosen before the cap and the sensor radius. -/
theorem StoppedRun.prior
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ten : T ≤ 10)
    (mem : MemLp H 2 volume) (ch : Continuous H) (far : Tendsto H (cocompact Space) (𝓝 0))
    (pos : ∀ i, 0 ≤ α i) (law : rate = fun i s => α i/s^3) (h : ∀ i, Measurable (rate i))
    (s : Column.Shared x y P.A P₀) (hc : P.c = c) (hq : P.q = 0.01)
    (trace : TraceBound v H i o Ψ D) (hQ : P₀ ≤ Q) (hn : 0 ≤ N)
    {Pcut : ℝ} (pa : 1 ≤ Pcut) (qa : Q ≤ Pcut)
    (ac : referenceCap e P.A P₀ D 10 P ≤ Pcut)
    (pN : 0 ≤ P.A+T*N) (R : ℝ) :
    ∃ X ≥ 0, ∀ L > Q, Pcut ≤ L → ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      Prior v H x y e T pt.le P P₀ R N Q L (Sensors.radial _ pN F hi) h C₀ X := by
  obtain ⟨B,_,free⟩ := LaunchCap.wall_free wall pt
  obtain ⟨_,_,sg⟩ := cube_rates pos law Pcut
  obtain ⟨X,pX,estimate⟩ := Tail.field_uniform masses_pos (charges e) h pa sg (stopBudget P T N)
    C₀ T (P.loss+shift P) B
  refine ⟨X,pX,?_⟩
  intro L ql al F fl hi Λ δ ε amp k r large pl unit lim thin small dl decay S st reach τ short
  obtain ⟨_,_,sl⟩ := cube_rates pos law L
  obtain ⟨J,_,_,_,_,life⟩ := StoppedRun.lifetime bd wall pt ql h sl P N e
  let σ := Sensors.radial _ pN F hi
  let G := combined P (σ.theta a.p) (σ.gain a.p P)
  obtain ⟨η,pe,v₀⟩ := estimate L al sl G J
  have s₀ := SheetRun.settings hc hq P₀ (le_refl P.A) e D (ac.trans al) pN hi
    (le_add_of_nonneg_right (mul_nonneg pt.le hn)) fl
  have high := StoppedRun.high_scan r bd wall pt ql large pl unit lim small dl decay mem ch pos law
    fl s₀ s.inner s.outer short ((short.2.le.trans st).trans ten) (ac.trans al)
    s.start s.reach trace far thin reach ac η pe
  filter_upwards [large.eventually free,large.eventually life,high,reach τ short.2]
    with n init data bound long
  have l := data (unit n) (small n) (r n)
  have cost : Tail.Budget (r n).pulse (stopBudget P T N) C₀ Pcut L T J := by
    refine ⟨(r n).caps bd ql.le (unit n) (small n),qa,?_,l.2⟩
    filter_upwards [(r n).prepared.1.momentum] with z hz q
    exact hz fun h => q (closedBall_subset_closedBall (hQ.trans qa) h)
  exact v₀ cost (r n).prepared.2.2 (unit n)
    (fun t ht => init (r n).nominal _ _ (unit n) t (Icc_subset_Icc_right (r n).le ht))
    short.1 long bound

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
