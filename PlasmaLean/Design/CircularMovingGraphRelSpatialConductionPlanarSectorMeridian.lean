/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSharp

/-! # Opening signal for the angular mean and for actual sharp meridians -/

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


open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal
open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary
variable {ρ : ℝ} {A B J : Space → Space}

namespace Meridian
open Cuts

variable (m : BodyMask w)
    (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol)

/-- The displacement law pertains to the compact mean detector.
The kinetic side is the angular mean over actual meridional sections.
In addition, a positive measure of sharp half-planes exhibits the
signed lower bound, without prescribing their angles. -/
structure MeanSignal (δ h : ℝ) : Prop where
  current : ∀ t ∈ Icc (0:ℝ) 10, IntegrableOn (sectionCurrent (densitySI r t)) angles ∧
    currentSI r m.meanField t =
      (2*π)⁻¹ * ∫ θ in angles, sectionCurrent (densitySI r t) θ
  ordinary : ∀ t ∈ Icc (0:ℝ) 10, currentSI r m.meanField t = currentSI r angularUnit t
  joint : Integrable (Function.uncurry (fun t => sectionCurrent (densitySI r t)))
      ((volume.restrict (Ioc 0 10)).prod (volume.restrict angles))
  integrated : ∀ t ∈ Icc (0:ℝ) 10, ∀ i : Fin w.n, IntegrableOn (ratio r i t) angles ∧
    (∫ u in Ioc 0 t, detectorRatio r m.meanField i u) =
      (2*π)⁻¹ * ∫ θ in angles, ratio r i t θ
  opening : ∀ i, w.amps i ≠ 0 → DetectorSignal r m.meanField i δ h ∧ SharpSignal r i h

end Meridian

theorem Prepared.mean_meridian (u : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (m : BodyMask w) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
      ∀ tol, |tol| ≤ η → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W C Λ tol, Meridian.MeanSignal m r δ h := by
  filter_upwards [u.mean_signals m pd] with h good
  obtain ⟨η,p,a⟩ := good
  refine ⟨η,p,?_⟩
  filter_upwards [a,m.mean_ready,eventually_gt_atTop (0:ℝ)] with Λ g k pl tol b C r
  exact ⟨fun _ ht => Meridian.mean_SI m r u.pe pl k.2 ht,
    fun _ ht => m.unmasked_current r u.pe pl k.2 ht,Meridian.section_int m r u.pe pl k.2 le_rfl,
    fun _ ht => Meridian.net_mean m r u.pe pl k.2 ht.2,
    fun i pi => ⟨g tol b C r i pi, Meridian.sharp m r u.pe pl k.2 pi (g tol b C r i pi)⟩⟩

/-- The signed cubic opening survives for the physical angular mean
with no gradient correction, and forces a family of sharp cuts to
exceed the lower threshold on each sufficiently short interval. -/
theorem device_mean_meridian (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    (pe : 0 < ε) :
    Nonempty (BodyMask w) ∧ (∃ i, w.amps i ≠ 0) ∧
    (∀ i, w.amps i ≠ 0 → 0 < relativeLower w x ε i 0) ∧
    ∃ (par : Parameters) (P₀ R₀ N Q : ℝ) (d₀ : 0 ≤ par.A + 10*N),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
        (∀ᶠ Λ : ℝ in atTop, 0 < Λ ∧ ∃ r :
          MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
            (fun i s => α i/s^3) w.W C Λ, r.Canonical) ∧
        ∀ (m : BodyMask w),
        ∀ δ > (0:ℝ),
          ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
            ∀ tol, |tol| ≤ η → ∀ C', ∀ r :
              MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
                (fun i s => α i/s^3) w.W C' Λ tol,
                Meridian.MeanSignal m r δ h := by
  obtain ⟨par,P₀,R₀,N,Q,D,d₀,h⟩ := preparation w x y pe
  refine ⟨body_mask w,w.winding_nonzero,fun _ p => relativeLower_pos w x pe p 0,
    par,P₀,R₀,N,Q,d₀,?_⟩
  intro α pos
  filter_upwards [h α pos] with L hl
  obtain ⟨C,_,_,_,k⟩ := hl
  refine ⟨C,?_⟩
  intro F fl hi
  obtain ⟨ready,available⟩ := k F fl hi
  refine ⟨?_,fun m _ pd => ready.mean_meridian m pd⟩
  filter_upwards [available] with Λ z
  obtain ⟨p,_,⟨u⟩,_⟩ := z.1
  obtain ⟨r,m,_⟩ := z.2 u
  exact ⟨p,r,m⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
