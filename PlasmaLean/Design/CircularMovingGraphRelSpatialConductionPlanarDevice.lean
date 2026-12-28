/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarUniformIntervals

/-! # Finite-dilation meridional probe in the canonical device family -/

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

/-- The positive lower-bound coefficient for a nonzero winding. -/
def relativeLower (w : Device τ b) (x : Zone w.a c 1) (ε : ℝ) (i : Fin w.n) (φ : ℝ) :=
  pressureUnit / |w.amps i| * total x (chargeUnit ε) *
    |Stress.meridional (Forms.torusMap w.v.R w.v.z) w.v.G φ| / 24

theorem relativeLower_pos (w : Device τ b) (x : Zone w.a c 1) (pe : 0 < ε)
    {i : Fin w.n} (pi : w.amps i ≠ 0) (φ : ℝ) : 0 < relativeLower w x ε i φ := by
  have p : 0 < pressureUnit := by
    rw [← (units pe).1]
    exact mul_pos pe (sq_pos_of_pos (electric_pos pe))
  have h : Stress.meridional (Forms.torusMap w.v.R w.v.z) w.v.G φ ≠ 0 := by
    intro e
    have s := (w.inner φ).1
    simp [e] at s
  have t := total_pos x (charge_pos pe).ne'
  unfold relativeLower
  positivity

theorem Prepared.uniform (a : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (i : Fin w.n) (pi : w.amps i ≠ 0) (φ : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
      ∀ tol, |tol| ≤ η → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W C Λ tol,
        relativeLower w x ε i φ * h^3 < |∫ t in Ioc 0 h, relativeProbe r i φ t| := by
  refine uniform_intervals (E := fun Λ tol C =>
    MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
      (fun i s => α i/s^3) w.W C Λ tol)
    (fun r h => relativeLower w x ε i φ * h^3 < |∫ t in Ioc 0 h, relativeProbe r i φ t|) ?_
  intro scale amp budget r large pos decay
  have ex := a.growing (r := r) large pos decay
  exact (ex.relative_nonzero a.pe a.bd a.large i pi φ).2.2

/-- Every device admits one choice of launch parameters with a nonempty
canonical family at all sufficiently large dilations. At each fixed
toroidal label, the paired meridional observation in amperes has a
nonzero signed time primitive relative to every active winding. The
bound holds uniformly over metered runs once the observation interval
is fixed, the preparation error is sufficiently small, and the scale is
sufficiently large. This tests a tubular neighborhood of the faces. -/
theorem device_nonzero (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    (pe : 0 < ε) :
    (∃ i, w.amps i ≠ 0) ∧
    ∃ (par : Parameters) (P₀ R₀ N Q : ℝ) (d₀ : 0 ≤ par.A + 10*N),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
        (∀ᶠ Λ : ℝ in atTop, 0 < Λ ∧ ∃ r :
          MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
            (fun i s => α i/s^3) w.W C Λ, r.Canonical) ∧
        ∀ i, w.amps i ≠ 0 → ∀ φ : ℝ, 0 < relativeLower w x ε i φ ∧
          ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
            ∀ tol, |tol| ≤ η → ∀ C', ∀ r :
              MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
                (fun i s => α i/s^3) w.W C' Λ tol,
                relativeLower w x ε i φ * h^3 < |∫ t in Ioc 0 h, relativeProbe r i φ t| := by
  obtain ⟨par,P₀,R₀,N,Q,D,d₀,h⟩ := preparation w x y pe
  refine ⟨w.winding_nonzero,par,P₀,R₀,N,Q,d₀,?_⟩
  intro α pos
  filter_upwards [h α pos] with L hl
  obtain ⟨C,_,_,_,k⟩ := hl
  refine ⟨C,?_⟩
  intro F fl hi
  obtain ⟨ready,available⟩ := k F fl hi
  refine ⟨?_,fun i pi φ => ⟨relativeLower_pos w x pe pi φ,ready.uniform i pi φ⟩⟩
  filter_upwards [available] with Λ z
  obtain ⟨p,_,⟨u⟩,_⟩ := z.1
  obtain ⟨r,m,_⟩ := z.2 u
  exact ⟨p,r,m⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
