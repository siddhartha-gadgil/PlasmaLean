/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelExposure

/-! # The source estimate includes the unresolved tritium layer -/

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

variable {β₀ : Fin 6 → ℝ} (r₀ : Physical d L hi β₀ K₀) (hL : b.Q ≤ L)

include hL in
theorem drive_match {y B : ℝ} (j : 0 ≤ α 1*t) (p : 0 ≤ η)
    (u : Angular.Bound (moving d α t - orbit d (α 1*t)) (η/2))
    (v : Angular.Bound (transport d (moving d α t) - transport d (orbit d (α 1*t))) (η/2))
    (k : dist (source r₀ (α 1*t)) (Z (y*t)) ≤ η/2+B) :
    Match d L hi Z α y t η (η+B) := by
  have e := orbit_input d hL j
  refine ⟨data (orbit d (α 1*t)),e.mem,e.truncated,
    (u.mono (half_le_self p)).congr (EventuallyEq.rfl.sub e.ae.symm),?_⟩
  intro _ r i s
  have q : collision (r.evolution.run i).source s (data (orbit d (α 1*t))) =ᵐ[Species.ν]
      scattering r₀ (orbit d (α 1*t)) := collision_fixed _ (orbit_sensors d hi j) _ _ _
  apply ((v.swap.add (difference_bound k)).mono (by linarith : η/2+(η/2+B) ≤ η+B)).congr
  filter_upwards [q,pack_ae (drive_mem r₀ hL j)] with z m n
  simp only [Pi.add_apply,Pi.sub_apply,m,source,n]
  rw [drive,Pi.sub_apply]
  ring

variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

include hL in
theorem Track.exposure (h : Track a y α)
    (m : ∀ i : Fin 6, i = 0 ∨ i = 2 → Tendsto (fun n => α n i / y n) atTop (𝓝 0)) :
    Tracks d L hi (orbitDrive r₀ a) y α := by
  intro T p η o
  obtain ⟨B,u,b⟩ := driver_bounded r₀ hL
  have q : 0 < η/(2*B) := by positivity
  filter_upwards [h.driver_close r₀ hL (half_pos o) p q,h.freeze d m T (half_pos o)]
    with n f l
  refine ⟨2*B,by positivity,η/(2*B),q.le,
    (div_mul_cancel₀ _ (by positivity : 2*B ≠ 0)).le,?_,?_⟩
  · intro t i j
    obtain ⟨v,w⟩ := l _ i j
    apply drive_match r₀ hL (mul_nonneg (h.pos n 1) i.le) o.le v w
    have g := b (Spectrum.finite (α n)) t i.le
    have z : (1 : Fin 6) ∉ (Spectrum.finite (α n)).lost := by simp [Spectrum.finite]
    rw [orbitDrive,ite_eq_right z] at g
    simp only [Spectrum.finite,max_eq_right (h.pos n 1)] at g
    have y₀ := b a _ (mul_nonneg (h.py n).le i.le)
    rw [dist_eq_norm]
    exact (norm_sub_le ..).trans (by linarith only [g,y₀,o])
  intro t i j
  obtain ⟨v,w⟩ := l _ i j.2
  have z := f (y n*t) j
  rw [← mul_assoc,div_mul_cancel₀ _ (h.py n).ne'] at z
  simpa only [add_zero] using drive_match (Z:=orbitDrive r₀ a) (y:=y n) (B:=0) r₀ hL (mul_nonneg (h.pos n 1) i.le) o.le v w
    (by rw [add_zero]; exact z)
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
