/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxSignedTransfer

/-! # Signed particle and kinetic energy bounds over small positive time intervals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {τ β c ε : ℝ} {d : Device τ β}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)
variable {k δ area : ℝ} {i : Fin 6} {w : Space → ℝ}

def Onset (k area δ band : ℝ) (D : Set Space) (t : ℝ) :=
  netCharge r k area D t / t < -band/k ∧
  0 < netEnergy r k area D t / t ∧
  6.5 * (netEnergy r k area D t / t) < 16 * (Fusion.keV * 10^20 * SI.light * δ / k)

variable {r}

theorem average_limit {f : ℝ → ℝ} {a : ℝ} (d : HasDerivWithinAt f a (Ici 0) 0)
    (z : f 0 = 0) : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 a) := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left] at d
  exact d.congr' (Eventually.of_forall fun t => by rw [slope_def_field,z,sub_zero,sub_zero])

theorem FaceLaw.onset (h : FaceLaw r k area δ D) (q : 0 < k) (j : 0 < δ)
    {band : ℝ} (b : charge x k δ < -band/k) :
    ∀ᶠ t in 𝓝[>] 0, Onset r k area δ band D t := by
  have c := average_limit h.charge_slope (by simp [netCharge,h.initial])
  have y := average_limit h.energy_slope (by simp [netEnergy,h.initial])
  obtain ⟨u,v⟩ := kinetic_bounds x d.sharp q j
  exact (c.eventually (eventually_lt_nhds b)).and
    ((y.eventually (eventually_gt_nhds u)).and
      ((y.const_mul (6.5:ℝ)).eventually (eventually_lt_nhds v)))

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
