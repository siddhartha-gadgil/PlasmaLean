/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCommonStop

/-! # Uniform field envelope before reaction and scattering choices -/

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

open Rel.Kernel.Local.Reaction (commonParameters)

/-- The field bound is chosen before the cap and the sensor radius. -/
theorem StoppedRun.common_prior (a : Rel.Kernel.Preparation)
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ten : T ≤ 10)
    (mem : MemLp H 2 volume) (ch : Continuous H) (far : Tendsto H (cocompact Space) (𝓝 0))
    (M₀ : ℝ)
    {M : ℝ} (pm : 0 ≤ M)
    (trace : TraceBound v H i o Ψ D) (hQ : P₀ ≤ Q) (hn : 0 ≤ N)
    {Pcut : ℝ} (pa : 1 ≤ Pcut) (qa : Q ≤ Pcut)
    (ac : referenceCap e M P₀ D 10 (commonParameters
      (show (52000:ℝ) ∈ Icc (52000:ℝ) 52002 by constructor <;> norm_num) pm) ≤ Pcut)
    (pN : 0 ≤ M+T*N) (R : ℝ) :
    ∃ X ≥ 0, ∀ L > Q, Pcut ≤ L → ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∀ {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9},
      Column.Shared x y M P₀ →
      ∀ {α : Fin 6 → ℝ}, (∀ i, 0 ≤ α i) → (∀ i, α i ≤ M₀) →
      ∀ {rate : Fin 6 → ℝ → ℝ}, rate = (fun i s => α i/s^3) → ∀ h : ∀ i, Measurable (rate i),
      Prior v H x y e T pt.le (commonParameters x.fit pm) P₀ R N Q L (Sensors.radial _ pN F hi) h C₀ X := by
  let P := commonParameters (show (52000:ℝ) ∈ Icc (52000:ℝ) 52002 by constructor <;> norm_num) pm
  obtain ⟨B,_,free⟩ := LaunchCap.wall_free wall pt
  obtain ⟨X,pX,estimate⟩ := Tail.field_for_box masses_pos (charges e) pa M₀ (stopBudget P T N)
    C₀ T (P.loss+shift P) B
  refine ⟨X,pX,?_⟩
  intro L ql al F fl hi c x y s α pos ceiling rate law h Λ δ ε amp k r large pl unit lim thin small dl decay S st reach τ short
  let P := commonParameters x.fit pm
  have hc : P.c = c := rfl
  have hq : P.q = 0.01 := rfl
  obtain ⟨_,_,sl⟩ := cube_rates pos law L
  obtain ⟨J,_,_,_,_,life⟩ := StoppedRun.lifetime bd wall pt ql h sl P N e
  let σ := Sensors.radial _ pN F hi
  let G := combined P (σ.theta a.p) (σ.gain a.p P)
  obtain ⟨η,pe,v₀⟩ := estimate h (box_of_cubic pos ceiling law _) L al sl G J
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
