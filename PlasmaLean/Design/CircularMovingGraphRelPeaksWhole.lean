/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksLocal

/-! # An instantaneous whole-section bound for any sequence of probe widths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval NNReal
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit Conduction.Bands GraphMetric.Cuts MeteredRun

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


variable {K : ℝ} {Y : Fin 4 → ℝ → Space} {offset width : ℕ → ℝ}

variable {κ : ℝ≥0} {ρ : ℝ} {time : ℕ → ℝ} {A : ℝ → ℝ → ℝ}

def instantCost (A : ℝ → ℝ → ℝ) (κ : ℝ≥0) (ρ : ℝ) :=
  instantFaceCost A (Bands.radius (2*κ) ρ) (Transit.reach (2*κ) ρ) +
  instantFaceCost A (Bands.radius (2*(2*κ)) ρ) (Transit.reach (2*(2*κ)) ρ)

theorem instantCost_pos (p : ∀ R K, 0 ≤ A R K) (κ : ℝ≥0) (ρ : ℝ) : 0 < instantCost A κ ρ :=
  add_pos (instantFaceCost_pos p _ _) (instantFaceCost_pos p _ _)

theorem LocalSnapshots.whole (v : LocalSnapshots r width A)
    (ex : Growing r α M P) (he : 0 < ε) (pos : ∀ R K, 0 ≤ A R K)
    (shape : PolarShape κ ρ w.v w.H) (pr : 0 < ρ)
    (pu : ∀ n, 0 < width n) (hu : ∀ᶠ n in atTop, width n ≤ 1)
    (off : ∀ n, |offset n| ≤ 1) (tm : ∀ n, time n ∈ Icc (0:ℝ) 10) :
    ∀ᶠ n in atTop, slabRate (r n) (offset n) (width n) (time n) ≤
      instantCost A κ ρ * scale n := by
  obtain ⟨sh,i,o⟩ := shape
  rw [← w.wall.first] at i
  rw [← w.wall.last] at o
  obtain ⟨Y,l⟩ := Bands.cover (device_inner w) pr i (fun q => sh.axis_floor _ (inner_body w q))
  obtain ⟨Y',l'⟩ := Bands.cover (device_outer w) pr o (fun q => sh.axis_floor _ (outer_body w q))
  have i₁ := v.face he pos (Bands.radius_pos _ pr) (.inl rfl) l pu off tm
  have i₂ := v.face he pos (Bands.radius_pos _ pr) (.inr rfl) l' pu off tm
  filter_upwards [i₁,i₂,ex.growing.eventually (eventually_ge_atTop 1),hu] with n a b p h
  rw [mul_comm (instantCost _ _ _)]
  exact (instant_faces (r n) he p (pu n) h (off n) (tm n) l l').trans
    (mul_le_mul_of_nonneg_left (add_le_add a b) (ex.positive n).le)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
