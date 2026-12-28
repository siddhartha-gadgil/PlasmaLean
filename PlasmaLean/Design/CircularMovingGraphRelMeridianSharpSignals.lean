/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpReadings
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorDevice
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorMeridian

/-! # Simultaneous launch signals on the measured pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.PlanarResponse.Opening

open Rel.Kernel Spatial


open MeteredRun

variable {τ β c ε P₀ R₀ N Q D L C Λ tol ρ γ η width U h B : ℝ} {κ : ℝ≥0}
    {w : Device τ β} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F}
    {α : Fin 6 → ℝ}

variable {σ δ T : ℝ}
    (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s rate w.W C Λ tol)

/-- Signals on one short prefix. The corrected and uncorrected tests
are distinguished, and the uncorrected mean has no prescribed azimuth. -/
structure Signals (m : BodyMask w) (p : SectorProfile σ) (θ : ℝ)
    (a : MeridionalForm w) (δ T : ℝ) : Prop where
  mean : Meridian.MeanSignal m r δ T
  weak : ∀ i, w.amps i ≠ 0 → WeakSignal r a i δ T
  sector : ∀ i, w.amps i ≠ 0 → DetectorSignal r (m.corrected p θ a) i δ T
  localized : ∀ i, w.amps i ≠ 0 → 0 < relativeLower w x ε i θ ∧
    relativeLower w x ε i θ * T^3 < |∫ t in Ioc 0 T, relativeProbe r i θ t|

theorem Prepared.localized (u : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α) (θ : ℝ) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ d → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i / s^3) w.W C Λ tol, ∀ i, w.amps i ≠ 0 →
        relativeLower w x ε i θ * T^3 < |∫ t in Ioc 0 T, relativeProbe r i θ t| := by
  classical
  let I := {i : Fin w.n // w.amps i ≠ 0}
  obtain ⟨i,hi⟩ := w.winding_nonzero
  have inst : Nonempty I := ⟨⟨i,hi⟩⟩
  filter_upwards [eventually_all.mpr (fun j : I => u.uniform j.val j.property θ)] with T ok
  choose η p good using ok
  obtain ⟨j,_,m⟩ := Finset.exists_min_image Finset.univ η Finset.univ_nonempty
  refine ⟨η j,p j,?_⟩
  filter_upwards [eventually_all.mpr good] with Λ z tol htol C r i pi
  let k : I := ⟨i,pi⟩
  exact z k tol (htol.trans (m k (Finset.mem_univ _))) C r

theorem Prepared.signals (u : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (m : BodyMask w) (p : SectorProfile σ) (θ : ℝ)
    (a : MeridionalForm w) (pd : 0 < δ) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ d → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i / s^3) w.W C Λ tol, Signals r m p θ a δ T := by
  filter_upwards [u.mean_meridian m pd,u.weak_signals a pd,u.sector_signals m p θ a pd,
    u.localized θ] with T mean weak sector probes
  obtain ⟨d₁,p₁,j₁⟩ := mean
  obtain ⟨d₂,p₂,j₂⟩ := weak
  obtain ⟨d₃,p₃,j₃⟩ := sector
  obtain ⟨d₄,p₄,j₄⟩ := probes
  refine ⟨_,lt_min (lt_min p₁ p₂) (lt_min p₃ p₄),?_⟩
  filter_upwards [j₁,j₂,j₃,j₄] with Λ k₁ k₂ k₃ k₄ tol b C r
  simp only [le_min_iff] at b
  exact ⟨k₁ tol b.1.1 C r,k₂ tol b.1.2 C r,k₃ tol b.2.1 C r,
    fun i pi => ⟨relativeLower_pos w x u.pe pi θ,k₄ tol b.2.2 C r i pi⟩⟩

end Conduction.PlanarResponse.Opening
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
