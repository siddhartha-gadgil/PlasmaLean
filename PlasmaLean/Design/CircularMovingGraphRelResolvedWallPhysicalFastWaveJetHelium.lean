/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetTransfer

/-! # The fast-helium crossover at fixed physical size -/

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

open Onset.Exposure Spectral

def three (α : Fin 6 → ℝ) := max (1+α 0+α 2) (α 1)

theorem three_one (h : ∀ i, 0 ≤ α i) : 1 ≤ three α :=
  ((le_add_of_nonneg_right (h 0)).trans (le_add_of_nonneg_right (h 2))).trans (le_max_left ..)

theorem three_slot (h : ∀ i, 0 ≤ α i) {i : Fin 6} (u : i < 3) : α i ≤ three α := by
  have l : 1+α 0+α 2 ≤ three α := le_max_left ..
  fin_cases i
  · exact ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (h 2))).trans l
  · exact le_max_right ..
  · exact (le_add_of_nonneg_left (add_nonneg zero_le_one (h 0))).trans l
  all_goals norm_num at u

def heliumSpectrum (s : ℝ) := Spectrum.finite (fun i => if i = 4 then s else 0)

/-- Fast helium sees exposure s. The fuel exposure is set to zero only
in the regular correction. The two launch dipoles are treated exactly. -/
def fastHelium (r : Physical d L hi α K) (s : ℝ) :=
  term (heliumSpectrum s) (chargeUnit ε) L (fun _ => pack (driver r))

theorem fastHelium_zero (r : Physical d L hi α K) : fastHelium r 0 = jet r 0 0 :=
  term_idle r (fun i _ _ => by simp [heliumSpectrum,Spectrum.finite])

theorem fastHelium_at (r : Physical d L hi a K₀) (α : Fin 6 → ℝ) (s : ℝ) :
    fastHelium r (α 4*s) =
      term (Spectrum.atTime (Spectral.keep {4} α) s) (chargeUnit ε) L
        (fun _ => pack (driver r)) := by
  have g : heliumSpectrum (α 4*s) = Spectrum.atTime (Spectral.keep {4} α) s := by
    unfold heliumSpectrum Spectrum.atTime
    congr 1
    funext i
    by_cases k : i = 4 <;> simp [k,Spectral.keep]
  rw [fastHelium,g]

theorem helium_response (r₀ : Physical d L hi a K₀) (h : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t > (0:ℝ), three α*t ≤ c →
      ‖(t^2)⁻¹ • regular r t - fastHelium r₀ (α 4*t)‖ ≤ η := by
  refine Spectral.transfer d L hi (fun α t => fastHelium r₀ (α 4*t))
    {i | i < 3} three three_one (fun j _ k => three_slot j k) ?_ p
  intro a y α l v
  let Z := fun _ : ℝ => pack (driver r₀)
  refine ⟨term a (chargeUnit ε) L Z,?_,fun _ q =>
    l.maxwell d (l.constant r₀ v) continuousOn_const h
      (fun i z => v i (by change i < 3; rcases z with rfl|rfl <;> norm_num)) q⟩
  have f := (l.keep {4}).continuous_term (q:=chargeUnit ε) (L:=L) (Z:=Z) (Zₙ:=fun _ => Z)
    (fun _ => continuousOn_const) (R:=‖pack (driver r₀)‖) (fun _ _ _ => le_rfl)
    (fun _ _ => tendsto_const_nhds)
  have i := idle_keep (a:=a) r₀ (fun i j => l.identify (v i j))
  unfold Z at *
  rw [i]
  exact f.congr' (Eventually.of_forall fun n => (fastHelium_at r₀ (α n) _).symm)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
