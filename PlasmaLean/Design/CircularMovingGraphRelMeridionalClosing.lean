/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridionalTail

/-! # An absolute bound over the full pulse at all sufficiently small widths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit Conduction.Transit.Flux GraphMetric.Cuts

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}

variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}



variable {K : ℝ}

theorem Growing.closing (ex : Growing r α M P) (he : 0 < ε)
    (pr : 0 < R)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (side : j = w.i ∨ j = w.o) (q : AnglePoint) (a : Admits K (outward w.Ψ j q)) :
    ∃ h > (0:ℝ), ∀ᶠ n in atTop, ∀ z : ℝ, |z| ≤ 1 → ∀ u ∈ Ioc 0 h,
      patchCharge (r n) R z u 10 (scale n • movedPoint w.Ψ j q) ≤
        patchCost R K + 1 := by
  let A := rateBound ε par N L R
  have pa : 0 ≤ A := rateBound_nonneg
  let T := 10-1/(A+1)
  have pd : 0 < A+1 := by positivity
  have s : T ∈ Ioo (0:ℝ) 10 := by
    unfold T
    exact ⟨sub_pos.mpr ((div_lt_iff₀ pd).mpr (by linarith)),sub_lt_self _ (by positivity)⟩
  have tail : (10-T)*A ≤ 1 := by
    rw [show 10-T = 1/(A+1) by unfold T; ring,div_mul_eq_mul_div,div_le_iff₀ pd]
    linarith
  obtain ⟨h,ph,m⟩ := ex.all_widths he s pr bd large side q a
  refine ⟨h,ph,?_⟩
  filter_upwards [m] with n b z hz u hu
  refine (passage_tail (r n) he R z _ hu.1 s).trans (add_le_add ?_ tail)
  rw [patchCharge_eq]
  exact b z hz u hu
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
