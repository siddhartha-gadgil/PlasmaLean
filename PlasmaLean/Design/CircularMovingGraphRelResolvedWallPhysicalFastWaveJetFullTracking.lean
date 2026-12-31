/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullScale

/-! # Matching the full-exposure drive to all angular approximants -/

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

namespace Full
variable {A : Fin 6 → ℝ≥0∞} {k : Mode}
variable {β₀ : Fin 6 → ℝ} (r₀ : Physical d L hi β₀ K₀) (p : b.Q ≤ L)
include p in
theorem agree (h : ∀ i, 0 ≤ α i) (j : 0 ≤ t) (u : 0 ≤ η) {y B : ℝ}
    (k : dist (force r₀ (realTime α t)) (Z (y*t)) ≤ B) :
    Match d L hi Z α y t η B := by
  have l := moving_input d p h j
  refine ⟨data (moving d α t),l.mem,l.truncated,?_,?_⟩
  · have b := difference_bound (show dist (pack (moving d α t)) (pack (moving d α t)) ≤ η by
      rw [dist_self]; exact u)
    apply b.congr
    exact ((pack_ae l.test.mem).sub ((pack_ae l.test.mem).trans l.ae.symm))
  intro _ r i s
  have q : collision (r.evolution.run i).source s (data (moving d α t)) =ᵐ[Species.ν]
      scattering r₀ (moving d α t) := collision_fixed _ (sensors d hi h j) _ _ _
  rw [force,state_real d h j] at k
  apply (difference_bound k).congr
  filter_upwards [q,pack_ae (input_drive r₀ p l)] with z m n
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,m,n]
  rfl

variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

include p in
theorem tracks (h : Track a y α) : Spectral.Tracks d L hi (driver r₀ a) y α := by
  intro T _ η o
  obtain ⟨B,u,b⟩ := force_bound r₀ p
  have q : 0 < η/(2*B) := by positivity
  filter_upwards [force_uniform r₀ p h o q T] with n f
  refine ⟨2*B,by positivity,η/(2*B),q.le,
    (div_mul_cancel₀ _ (by positivity : 2*B ≠ 0)).le,?_,?_⟩
  · intro t i j
    apply agree r₀ p (h.pos n) i.le o.le
    rw [dist_eq_norm,driver]
    exact (norm_sub_le ..).trans ((add_le_add (b _) (b _)).trans
      (by linarith only [o]))
  intro t i j
  apply agree r₀ p (h.pos n) i.le o.le
  have w := f _ j
  rw [mul_div_cancel_left₀ _ (h.py n).ne'] at w
  exact w

include p in
theorem term_limit (h : Track a y α) :
    Tendsto (fun n =>
      let a := Spectrum.atTime (α n) (y n)⁻¹
      term a (chargeUnit ε) L (driver r₀ a))
      atTop (𝓝 (term a (chargeUnit ε) L (driver r₀ a))) := by
  obtain ⟨B,_,u⟩ := force_bound r₀ p
  apply h.continuous_term (R:=B)
    (Zₙ:=fun n => driver r₀ (Spectrum.atTime (α n) (y n)⁻¹))
    (fun _ => (driver_cont r₀ p _).continuousOn)
    (fun _ _ _ => u _)
  intro t j
  refine (force_limit r₀ p h (φ:=id) tendsto_id (g:=fun _ => t) tendsto_const_nhds j.1).congr' ?_
  exact Eventually.of_forall fun n => by
    change force r₀ (realTime (α n) (t/y n)) = force r₀ (stage (Spectrum.atTime (α n) (y n)⁻¹) t)
    rw [stage_atTime _ (h.pos n) (h.py n)]

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
