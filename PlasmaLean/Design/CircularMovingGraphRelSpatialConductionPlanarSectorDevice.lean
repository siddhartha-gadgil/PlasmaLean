/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSignal

/-! # One release family supports all localized weak meridian measurements -/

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


variable {ρ : ℝ}

/-- The preparation tolerance and dilation threshold can be taken
simultaneously for every active winding of the same device. -/
theorem Prepared.sector_signals (u : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
      ∀ tol, |tol| ≤ η → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W C Λ tol,
        ∀ i, w.amps i ≠ 0 → DetectorSignal r (m.corrected p θ a) i δ h := by
  classical
  let I := {i : Fin w.n // w.amps i ≠ 0}
  obtain ⟨i,hi⟩ := w.winding_nonzero
  have inst : Nonempty I := ⟨⟨i,hi⟩⟩
  have all := eventually_all.mpr (fun j : I => u.sector_signal m p θ a j.val j.property pd)
  filter_upwards [all] with h ok
  choose η p good using ok
  obtain ⟨j,_,m⟩ := Finset.exists_min_image Finset.univ η Finset.univ_nonempty
  refine ⟨η j,p j,?_⟩
  filter_upwards [eventually_all.mpr good] with Λ z tol htol C r i pi
  let k : I := ⟨i,pi⟩
  exact z k tol (htol.trans (m k (Finset.mem_univ _))) C r

/-- The preparation and large momentum threshold are shared by all fixed
sector detectors, including arbitrarily narrow ones. The final dilation
threshold may depend on the detector, tolerated error and time. The
closed detector incorporates a compact gradient correction. -/
theorem device_sector_meridian (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    (pe : 0 < ε) :
    Nonempty (MeridionalForm w) ∧ Nonempty (BodyMask w) ∧
    (∀ ρ > (0:ℝ), Nonempty (SectorProfile ρ)) ∧ (∃ i, w.amps i ≠ 0) ∧
    (∀ i, w.amps i ≠ 0 → 0 < relativeLower w x ε i 0) ∧
    ∃ (par : Parameters) (P₀ R₀ N Q : ℝ) (d₀ : 0 ≤ par.A + 10*N),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
        (∀ᶠ Λ : ℝ in atTop, 0 < Λ ∧ ∃ r :
          MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
            (fun i s => α i/s^3) w.W C Λ, r.Canonical) ∧
        ∀ (m : BodyMask w) {ρ : ℝ} (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w),
        ∀ δ > (0:ℝ),
          ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
            ∀ tol, |tol| ≤ η → ∀ C', ∀ r :
              MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
                (fun i s => α i/s^3) w.W C' Λ tol,
                ∀ i, w.amps i ≠ 0 → DetectorSignal r (m.corrected p θ a) i δ h := by
  obtain ⟨par,P₀,R₀,N,Q,D,d₀,h⟩ := preparation w x y pe
  refine ⟨meridional_form w,body_mask w,fun _ h => sector_profile h,w.winding_nonzero,fun _ p => relativeLower_pos w x pe p 0,
    par,P₀,R₀,N,Q,d₀,?_⟩
  intro α pos
  filter_upwards [h α pos] with L hl
  obtain ⟨C,_,_,_,k⟩ := hl
  refine ⟨C,?_⟩
  intro F fl hi
  obtain ⟨ready,available⟩ := k F fl hi
  refine ⟨?_,fun m _ p θ a _ pd => ready.sector_signals m p θ a pd⟩
  filter_upwards [available] with Λ z
  obtain ⟨p,_,⟨u⟩,_⟩ := z.1
  obtain ⟨r,m,_⟩ := z.2 u
  exact ⟨p,r,m⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
