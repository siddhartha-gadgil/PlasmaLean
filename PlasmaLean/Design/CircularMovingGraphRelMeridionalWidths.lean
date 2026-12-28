/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridionalBand

/-! # Absolute current bounds at all smaller widths in one measured patch -/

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

def patchCost (R K : ℝ) := 2*carrierSI * (2*(10*Transit.cost (R+1+K)+1)) + 2

theorem patchCost_pos (R K : ℝ) : 0 < patchCost R K := by
  have a := carrierSI_pos
  have c := cost_nonneg (R+1+K)
  unfold patchCost
  positivity

theorem Growing.all_widths (ex : Growing r α M P) (he : 0 < ε)
    (short : T ∈ Ioo (0:ℝ) 10) (pr : 0 < R)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (side : j = w.i ∨ j = w.o) (q : AnglePoint) (a : Admits K (outward w.Ψ j q)) :
    ∃ h > (0:ℝ), ∀ᶠ n in atTop, ∀ z : ℝ, |z| ≤ 1 → ∀ u ∈ Ioc 0 h,
      (2*u)⁻¹ * passage (r n) T (patch R z u) (scale n • movedPoint w.Ψ j q) ≤
        patchCost R K := by
  obtain ⟨C,_,v⟩ := ex.thin_passage he short pr zero_lt_one
  have l : Tendsto (fun h : ℝ => C*√h) (𝓝[>] 0) (𝓝 0) := by
    have f : Continuous (fun h : ℝ => C*√h) := by fun_prop
    simpa using (f.continuousAt.tendsto (x:=0)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have u : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨h,⟨ph,hh⟩,small⟩ := (u.and (l.eventually_lt_const zero_lt_one)).exists
  refine ⟨h,ph,?_⟩
  filter_upwards [ex.shifted_inventory short bd large side q a (R+1) ph] with n b z j u m
  refine (v n _ z h u m.1 m.2 (show h < 1 from hh).le).trans ?_
  unfold patchCost
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (b z j) (mul_nonneg (by norm_num) carrierSI_pos.le))
    (by linarith)
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
