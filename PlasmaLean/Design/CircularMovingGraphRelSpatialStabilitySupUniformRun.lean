/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupQuiet

/-! # Common absolute response caps for all regularizations on the winding family -/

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

namespace Supremum

open Rel.Transfer.Sensors (shift)
variable {X C C₀ : ℝ}


def ControlledBackground (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (n : ℕ) (X : ℝ) :=
  let d := r.run n
  Background d.source r.meas masses masses_pos (r.k n) pt d.D (r.ε n) (Λ*R)
    d.w d.u₀ d.u d.f 10 (P.A+10*N) L 10 X

theorem backgrounds (bd : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pl : Q ≤ L) (sg : Pulse.Sample.Singular L rate)
    (h : ∀ i, Measurable (rate i)) (P : Parameters) (N e : ℝ) :
    ∃ X, ∀ᶠ Λ : ℝ in atTop, ∀ {a : Rel.Kernel.Preparation} {c : ℝ}
      {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
      {P₀ R tol : ℝ} {s : Sensors} {pt : (0:ℝ) ≤ 10}
      (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol),
      ∀ᶠ n in atTop, ControlledBackground r n X := by
  obtain ⟨F,_,d⟩ := LaunchCap.wall_free wall (by norm_num : (0:ℝ) < 10)
  obtain ⟨X,_,z⟩ := Retarded.field_uniform masses_pos (charges e) h sg
    (stopBudget P 10 N) C₀ 10 (P.loss+shift P) F
  refine ⟨X,?_⟩
  filter_upwards [d] with Λ d₀ a c x y P₀ R tol s pt r
  filter_upwards [r.full] with n hn
  let u := r.run n
  have cap := u.caps bd pl (r.unit n) (r.pos n)
  have off (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :=
    u.support t (Icc_subset_Icc_right hn.ge ht)
  have full : Retarded.Caps u.full (stopBudget P 10 N) C₀ L 10 :=
    ⟨le_rfl,pl,fun t ht => cap.phase t (Icc_subset_Icc_right hn.ge ht),
      fun t ht => cap.gain t (Icc_subset_Icc_right hn.ge ht),off,r.pos n,cap.winding⟩
  have j := z full u.prepared.2.2 (r.unit n) (d₀ u.nominal (r.k n) _ (r.unit n))
  refine ⟨u.full,r.pos n,pl,⟨?_,off⟩,pt,le_rfl,le_rfl,C₀,cap.winding,j⟩
  intro t ht
  exact (u.full.evolution.box _ ht).mono
    (add_le_add_right (mul_le_mul_of_nonneg_right ht.2 u.source.safe.growth) _)

theorem plasma_benchmark (ref : ReferenceCell a s P 10 L (inventory x).profile (inventory x).cell)
    (c : Mild.Column.Shared x y P.A P₀) (hn : 0 ≤ N) :
    Benchmark (combined P (s.theta a.p) (s.gain a.p P)) (P.loss+shift P)
      10 (P.A+10*N) L (inventory x).profile (inventory x).cell := by
  refine ⟨ref.smooth,ref.compact,ref.radial,ref.agrees,ref.ode,?_,ref.cap⟩
  intro t ht
  filter_upwards [(inventory x).cell_ae t] with z e
  rw [e]
  exact Icc_subset_Icc_right (le_add_of_nonneg_right (mul_nonneg (by norm_num) hn))
    (c.inner.density t ht z)

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
