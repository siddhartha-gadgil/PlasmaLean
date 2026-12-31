/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetKernelTrack

/-! # Scaled current convergence for a short physical pulse -/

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

variable {G : ℝ → PhaseHilbert}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

/-- The angular propagation of a prescribed continuous drive controls
the current after subtracting the exact moving launch current. -/
theorem Track.current_limit (d₀ : Loaded b W S w Λ)
    (h : Track a y α) (hG : Tracks d₀ L hi G y α)
    (cg : ContinuousOn G (Ici 0)) (hL : b.Q ≤ L)
    (u : 0 < T) :
    ∀ η > (0:ℝ), ∀ᶠ n in atTop,
      ∀ {K'} (r : Physical d₀ L hi (α n) K'),
        ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y n)),
          ‖y n • (r.evolution.J t - entry d₀) -
            (y n*t) • pulseSlope d₀.profile.data (α n) t -
            a.applyTo (chargeUnit ε) L G (y n*t)‖ ≤ η := by
  intro η p
  obtain ⟨K,j,k⟩ := budget_exists b L hi
  let A := Spectrum.trialCost (chargeUnit ε) L T K
  let B := T*‖Exposure.current (chargeUnit ε) L‖
  have l : 0 ≤ A := Spectrum.trialCost_nonneg _ _ j u.le
  have m : 0 ≤ B := mul_nonneg u.le (norm_nonneg _)
  let δ := η/(A+B+1)
  have v : 0 < δ := by unfold δ; positivity
  obtain ⟨X,Y,w,f,o⟩ := a.uniform (isCompact_Icc (a:=(0:ℝ)) (b:=T+1))
    (cg.mono (fun _ s => s.1)) v
  filter_upwards [h.plan d₀ L hi G w (by positivity : 0 ≤ T+1) o v,
    h.current_scaled d₀ hG hL k j v u,
    h.near w (chargeUnit ε) L T v,h.high.eventually (eventually_gt_atTop 0)]
    with n c g j₀ e _ r

  filter_upwards [g c r,ae_restrict_mem measurableSet_Ioc] with t q b
  have i : y n*t ∈ Icc (0:ℝ) T := ⟨mul_nonneg e.le b.1.le,
    (mul_comm ..).trans_le ((le_div_iff₀ e).mp b.2)⟩
  have z := approximation_gap a (chargeUnit ε) L cg o f v i
  rw [w.correct f (chargeUnit ε) L i.1,norm_sub_rev] at z
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add q
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (j₀ _ i) z))).trans ?_)
  change A*δ + (δ + B*δ) ≤ η
  exact le_of_eq ((show A*δ + (δ + B*δ) = (A+B+1)*δ by ring).trans
    (mul_div_cancel₀ _ (by positivity : A+B+1 ≠ 0)))
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
