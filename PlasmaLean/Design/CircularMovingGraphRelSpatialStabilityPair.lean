/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityLocal

/-! # Uniform local stability on both plasma cells -/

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

/-- Uniform unit-ball estimates in both plasma regions. The constants
do not depend on the distance to the magnetic axis. A centre may be as
close as thirteen light-seconds from a current sheet. -/
def Pair (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol) (B : ℝ) :=
  ∀ b : Space, b ∉ cthickening 13 (frontier (scaledInner v Λ)) →
    b ∉ cthickening 13 (frontier (scaledOuter v Λ)) →
    (b ∈ scaledInner v Λ → Bounded r (inventory x).profile b 1 B) ∧
    (b ∉ scaledInner v Λ → b ∈ scaledOuter v Λ → Bounded r (inventory y).profile b 1 B)

/-- The bound is quadratic in the perturbation amplitude in squared
energy. The constants are fixed for each choice of sensors. -/
theorem pair (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (p : Settings s P M P' L c) (h : Column.Shared x y M P') (e : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {tol Λ P₀ R N Q : ℝ} {rate : Fin 6 → ℝ → ℝ}
      {pt : (0:ℝ) ≤ 10} (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol),
      0 < Λ → Pair r (D*tol^2) := by
  obtain ⟨K₁,a₁,h₁⟩ := bulk (v:=v) (H:=H) (x:=x) (y:=y) (p.ref h.inner le_rfl) e
  obtain ⟨K₂,a₂,h₂⟩ := bulk (v:=v) (H:=H) (x:=x) (y:=y) (p.ref h.outer le_rfl) e
  let c := volume.real (ball (0:Space) 12)
  refine ⟨max K₁ K₂ * c,mul_nonneg (le_max_of_le_left a₁) ENNReal.toReal_nonneg,?_⟩
  intro tol Λ P₀ R N Q rate pt r pl b f g
  have j := CompleteRun.shield wall pl f g
  have jj : closedBall b (12+1) ⊆ Dilation.back Λ ⁻¹' away v := by norm_num; exact j
  have bound {k : ℝ} (h : k ≤ max K₁ K₂) :
      k * volume.real (ball b 12) * tol^2 ≤ max K₁ K₂ * c * tol^2 := by
    have v : volume.real (ball b 12) = c := by
      exact Measure.addHaar_real_ball_center volume b 12
    rw [v]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg)
      (sq_nonneg _)
  constructor
  · intro i
    have si : ball b 12 ⊆ scaledInner v Λ := fun z hz => (CompleteRun.same_side f z hz).mpr i
    exact (h₁ r zero_le_one (by norm_num) (inner_start _ si) jj).mono (bound (le_max_left ..))
  intro ni o
  have di : Disjoint (ball b 12) (scaledInner v Λ) :=
    disjoint_left.mpr fun z hz j => ni ((CompleteRun.same_side f z hz).mp j)
  have so : ball b 12 ⊆ scaledOuter v Λ := fun z hz => (CompleteRun.same_side g z hz).mpr o
  exact (h₂ r zero_le_one (by norm_num) (middle_start _ di so) jj).mono (bound (le_max_right ..))

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
