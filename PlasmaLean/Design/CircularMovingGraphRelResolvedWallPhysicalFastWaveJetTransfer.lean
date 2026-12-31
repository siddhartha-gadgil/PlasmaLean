/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetKeep

/-! # Uniform approximation from convergence at every limiting spectrum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

theorem transfer (d : Loaded b W S w Λ) (L : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
    (P : (Fin 6 → ℝ) → ℝ → MaxwellGroup.State)
    (U : Set (Fin 6)) (f : (Fin 6 → ℝ) → ℝ)
    (one : ∀ {α}, (∀ i, 0 ≤ α i) → 1 ≤ f α)
    (cap : ∀ {α}, (∀ i, 0 ≤ α i) → ∀ i ∈ U, α i ≤ f α)
    (h : ∀ {a y α}, Track a y α →
      (∀ i ∈ U, Tendsto (fun n => α n i/y n) atTop (𝓝 0)) →
      ∃ V : MaxwellGroup.State,
        Tendsto (fun n => P (α n) (y n)⁻¹) atTop (𝓝 V) ∧
        ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ {K'} (r : Physical d L hi (α n) K'),
          ‖((1/y n)^2)⁻¹ • regular r (1/y n) - V‖ ≤ η) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t > (0:ℝ), f α*t ≤ c →
      ‖(t^2)⁻¹ • regular r t - P α t‖ ≤ η := by
  by_contra! n
  let z (k : ℕ) := 1 / ((k:ℝ)+1)
  have l (k : ℕ) : z k ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold z; positivity,one_div_le_one_div_of_le zero_lt_one
      (le_add_of_nonneg_left (Nat.cast_nonneg k)) |>.trans_eq (div_one _)⟩
  have m : Tendsto z atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose α j K r t u g e using fun k => n (z k) (l k)
  have w k := (le_mul_of_one_le_left (u k).le (one (j k))).trans (g k)
  have b := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds m
    (fun k => (u k).le) w
  let y k := (t k)⁻¹
  have v : Tendsto y atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨b,Eventually.of_forall u⟩)
  obtain ⟨a,φ,k,i⟩ := Spectral.extract y α (fun k => inv_pos.mpr (u k)) j v
  have o (i : Fin 6) (k : i ∈ U) :
      Tendsto (fun n => α n i / y n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds m ?_ ?_
    · exact fun n => div_nonneg (j n _) (inv_pos.mpr (u n)).le
    intro n
    dsimp only [y]
    rw [div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right (cap (j n) i k) (u n).le).trans (g n)
  obtain ⟨V,c,q⟩ := h i (fun i l => (o i l).comp k.tendsto_atTop)
  obtain ⟨k,w,x⟩ := ((q _ (half_pos p)).and
    (c.eventually (Metric.ball_mem_nhds V (half_pos p)))).exists
  rw [dist_eq_norm,norm_sub_rev] at x
  have g := (norm_sub_le_norm_sub_add_norm_sub _ V _).trans (add_le_add (w (r (φ k))) x.le)
  rw [add_halves] at g
  exact (e (φ k)).not_ge (by simpa [y] using g)
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
