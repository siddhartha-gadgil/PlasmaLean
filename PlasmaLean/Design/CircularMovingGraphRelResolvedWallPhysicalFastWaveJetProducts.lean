/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetColdClock

/-! # The fast-helium profile has a strong limit at infinite exposure -/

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

def withoutFast : Spectrum where
  k := fun _ => 0
  lost := {4}
  pos _ := le_rfl
  zero _ _ := rfl

/-- The limit keeps the other launch channels and suppresses slot four. -/
def heliumLimit (r : Physical d L hi α K) :=
  term withoutFast (chargeUnit ε) L (fun _ => pack (driver r))

theorem helium_transfer (r : Physical d L hi α K)
    {l : Filter ℝ} [l.IsCountablyGenerated] {a : Spectrum}
    (finite : ∀ i ∉ a.lost, Tendsto (fun s => (heliumSpectrum s).k i) l (𝓝 (a.k i)))
    (lost : ∀ i ∈ a.lost, Tendsto (fun s => (heliumSpectrum s).k i) l atTop) :
    Tendsto (fastHelium r) l (𝓝 (term a (chargeUnit ε) L (fun _ => pack (driver r)))) := by
  rw [tendsto_iff_seq_tendsto]
  intro z p
  let y := fun n : ℕ => (n:ℝ)+1
  let f := fun n i => (heliumSpectrum (z n)).k i * y n
  have py (n : ℕ) : 0 < y n := by unfold y; positivity
  have g (i : Fin 6) : (fun n => f n i/y n) = (fun s => (heliumSpectrum s).k i) ∘ z :=
    funext fun n => mul_div_cancel_right₀ _ (py n).ne'
  have tr : Track a y f := {
    py := py
    pos := fun n i => mul_nonneg ((heliumSpectrum _).pos _) (py n).le
    high := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    finite := fun i u => by rw [g]; exact (finite i u).comp p
    diverge := fun i u => by rw [g]; exact (lost i u).comp p }
  let Z := fun _ : ℝ => pack (driver r)
  have w := tr.continuous_term (q:=chargeUnit ε) (L:=L) (Z:=Z) (Zₙ:=fun _ => Z)
    (fun _ => continuousOn_const) (R:=‖pack (driver r)‖) (fun _ _ _ => le_rfl)
    (fun _ _ => tendsto_const_nhds)
  refine w.congr' (Eventually.of_forall fun n => ?_)
  have eq : Spectrum.atTime (f n) (y n)⁻¹ = heliumSpectrum (z n) := by
    have b : (fun i => f n i * (y n)⁻¹) = (heliumSpectrum (z n)).k :=
      funext fun i => by rw [← div_eq_mul_inv]; exact congrFun (g i) n
    rw [Spectrum.atTime,b]
    simp [heliumSpectrum,Spectrum.finite]
  rw [eq]
  rfl

theorem helium_infinite (r : Physical d L hi α K) :
    Tendsto (fastHelium r) atTop (𝓝 (heliumLimit r)) := by
  apply helium_transfer (a:=withoutFast)
  · intro i h
    have b : i ≠ 4 := h
    simp [withoutFast,heliumSpectrum,Spectrum.finite,b]
  intro i h
  have b : i = 4 := h
  simp only [b,heliumSpectrum,Spectrum.finite,ite_true]
  exact tendsto_atTop_mono (fun _ => le_max_right ..) tendsto_id

theorem helium_continuous (r : Physical d L hi α K) : Continuous (fastHelium r) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply helium_transfer (a:=heliumSpectrum z)
  · intro i _
    by_cases k : i = 4
    · have h : ContinuousAt (fun s => max (0:ℝ) s) z := by fun_prop
      simpa [heliumSpectrum,Spectrum.finite,k] using h.tendsto
    simp [heliumSpectrum,Spectrum.finite,k]
  simp [heliumSpectrum,Spectrum.finite]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
