/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksWhole

/-! # Taking the time and offset after the run -/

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

theorem after_measurement {good : ℕ → ℝ → ℝ → Prop}
    (seq : ∀ offset time : ℕ → ℝ, (∀ n, |offset n| ≤ 1) →
      (∀ n, time n ∈ Icc (0:ℝ) 10) → ∀ᶠ n in atTop, good n (offset n) (time n)) :
    ∀ᶠ n in atTop, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10, good n z t := by
  classical
  have pick (n) : ∃ z : ℝ, |z| ≤ 1 ∧ ∃ t ∈ Icc (0:ℝ) 10,
      (good n z t → ∀ y : ℝ, |y| ≤ 1 → ∀ s ∈ Icc (0:ℝ) 10, good n y s) := by
    by_cases h : ∀ y : ℝ, |y| ≤ 1 → ∀ s ∈ Icc (0:ℝ) 10, good n y s
    · exact ⟨0,by norm_num,0,by simp,fun _ => h⟩
    push Not at h
    obtain ⟨z,u,t,v,b⟩ := h
    exact ⟨z,u,t,v,fun g => (b g).elim⟩
  choose z hz t ht p using pick
  filter_upwards [seq z t hz ht] with n q using p n q

theorem LocalSnapshots.uniform (v : LocalSnapshots r width A)
    (ex : Growing r α M P) (he : 0 < ε) (pos : ∀ R K, 0 ≤ A R K)
    (shape : PolarShape κ ρ w.v w.H) (pr : 0 < ρ)
    (pu : ∀ n, 0 < width n) (hu : ∀ᶠ n in atTop, width n ≤ 1) :
    ∀ᶠ n in atTop, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
      slabRate (r n) z (width n) t ≤ instantCost A κ ρ * scale n := by
  apply after_measurement
  exact fun _ _ off tm => v.whole ex he pos shape pr pu hu off tm

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
