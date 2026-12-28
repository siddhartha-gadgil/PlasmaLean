/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksEnlarge

/-! # Simultaneous instantaneous bounds on every compact range of widths -/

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

variable {κ : ℝ≥0} {ρ : ℝ}

/-- The resolution floor is arbitrary. The coefficient does not depend on
the floor. The tolerance and scale threshold can depend on it. -/
theorem Prepared.simultaneous_rates (prep : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (shape : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) (ph : 0 < h) :
    ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ η → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
        (Sensors.radial _ d₀ F hi) (fun i s => α i/s^3) w.W C Λ tol,
      ∀ u ∈ Icc h 1, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
        slabRate r z u t ≤ (2 * instantCost snapshotCost κ ρ) * Λ := by
  refine uniform_releases (E:=fun Λ tol C => MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
        (Sensors.radial _ d₀ F hi) (fun i s => α i/s^3) w.W C Λ tol)
    (fun {Λ _ _} r => ∀ u ∈ Icc h 1, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
      slabRate r z u t ≤ (2 * instantCost snapshotCost κ ρ) * Λ) ?_
  intro scale amp budget r large p vanish
  have ex := prep.growing (r:=r) large p vanish
  obtain ⟨s,f,sub,cover⟩ := finite_widths ph
  have common : ∀ᶠ n in atTop, ∀ u ∈ s, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
      slabRate (r n) z u t ≤ instantCost snapshotCost κ ρ * scale n := by
    refine (eventually_all_finite f).mpr ?_
    intro u hu
    have a := sub hu
    exact LocalSnapshots.uniform (ex.fixed_inventory prep.bd prep.large a.1) ex prep.pe
      (fun R K => (snapshotCost_pos R K).le) shape pr (fun _ => a.1) (.of_forall fun _ => a.2)
  filter_upwards [common] with n hn u hu z hz t ht
  obtain ⟨y,hy,l,b⟩ := cover u hu
  have pos := instantCost_pos (fun R K => (snapshotCost_pos R K).le) κ ρ
  rw [mul_assoc (2:ℝ)]
  exact slabRate_enlarge (r n) prep.pe (ph.trans_le hu.1) l b
    (mul_pos pos (p n)).le z t (hn _ hy _ hz _ ht)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
