/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksAll

/-! # Canonical release and early signals on the peak-controlled device -/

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

variable {A : ℝ → ℝ → ℝ}

/-- Peak bounds and the short-time signals hold for one and the same
canonical release. The estimates also hold on the entire nearby metered
class for each prescribed choice of the probes. -/
def PeakPrescribed (w : Device τ β) (ε width η γ : ℝ) : Prop :=
  Nonempty (MeridionalForm w) ∧ Nonempty (BodyMask w) ∧
  (∀ ρ > (0:ℝ), Nonempty (SectorProfile ρ)) ∧ (∃ i, w.amps i ≠ 0) ∧
  ∀ {c : ℝ} (x : Zone w.a c 1) (y : Zone w.a c 0.9),
    ∃ (par : Parameters) (P₀ R₀ N Q D : ℝ) (d₀ : 0 ≤ par.A + 10*N),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 < α i) →
      ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
        Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α ∧
        ∀ (m : BodyMask w) {σ : ℝ} (p : SectorProfile σ) (θ : ℝ) (a : MeridionalForm w),
        ∀ δ > (0:ℝ), ∀ᶠ T in 𝓝[>] (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
          0 < Λ ∧
          (∃ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
            (fun i s => α i / s^3) w.W C Λ,
              r.Canonical ∧ AllReadings r width η γ ∧ Signals r m p θ a δ T) ∧
          ∀ tol, |tol| ≤ d → ∀ C',
            ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
              (fun i s => α i / s^3) w.W C' Λ tol, AllReadings r width η γ ∧ Signals r m p θ a δ T

theorem AllWidths.prescribed (q : AllWidths w ε width η γ) (he : 0 < ε) :
    PeakPrescribed w ε width η γ := by
  refine ⟨meridional_form w,body_mask w,fun _ h => sector_profile h,w.winding_nonzero,?_⟩
  intro c x y
  obtain ⟨par,P₀,R₀,N,Q,D,d₀,h⟩ := preparation w x y he
  refine ⟨par,P₀,R₀,N,Q,D,d₀,?_⟩
  intro α pos
  filter_upwards [h α (fun i => (pos i).le)] with L hl
  obtain ⟨C,_,_,_,k⟩ := hl
  refine ⟨C,?_⟩
  intro F fl hi
  obtain ⟨ready,available⟩ := k F fl hi
  obtain ⟨d₁,p₁,upper⟩ := q ready pos
  refine ⟨ready,?_⟩
  intro m σ p θ a δ pd
  filter_upwards [ready.signals m p θ a pd] with T good
  obtain ⟨d₂,p₂,lower⟩ := good
  refine ⟨_,lt_min p₁ p₂,?_⟩
  filter_upwards [available,upper,lower] with Λ z hiL loL
  obtain ⟨p,_,⟨u⟩,_⟩ := z.1
  obtain ⟨r,b,_⟩ := z.2 u
  exact ⟨p,⟨r,b,hiL 0 (by simpa using p₁.le) C r,loL 0 (by simpa using p₂.le) C r⟩,
    fun tol b C' r => ⟨hiL tol (le_min_iff.mp b).1 C' r,loL tol (le_min_iff.mp b).2 C' r⟩⟩


end Conduction.PlanarResponse.Opening
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
