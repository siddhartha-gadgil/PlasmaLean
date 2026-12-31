/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullMaxwell

/-! # A uniform second-order expansion on the full six-rate orthant -/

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

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


open Onset.Exposure Spectral

/-- Regular coefficient for a vector of normalized angular strengths.
The driver is the collision and drift of the explicitly rotated launch. -/
def orbitJet (r₀ : Physical d L hi a K₀) (v : Spectrum) :=
  Spectral.term v (chargeUnit ε) L (Full.driver r₀ v)

def fullJet (r₀ : Physical d L hi a K₀) (α : Fin 6 → ℝ) (t : ℝ) :=
  orbitJet r₀ (Spectrum.atTime α t)

theorem orbit_electric (r₀ : Physical d L hi a K₀) (h : b.Q ≤ L) (U : Spectrum) :
    Onset.project (orbitJet r₀ U) = orbitJet r₀ U := by
  let X := Full.driver r₀ U
  have c : ContinuousOn X (Ici 0) := (Full.driver_cont r₀ h U).continuousOn
  have l : IntegrableOn (U.applyTo (chargeUnit ε) L X) (Ioc 0 1) :=
    ((Spectral.slope_cont _ _ _ c).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [orbitJet,Spectral.term,map_neg,← Onset.project.integral_comp_comm l]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
  rw [Spectrum.applyTo,← Onset.project.integral_comp_comm
    (U.integrable (chargeUnit ε) (L:=L) (c.mono Icc_subset_Ici_self))]
  refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
  rw [Spectrum.kernel,ContinuousLinearMap.comp_apply,(U.mask (t-s)).read,Exposure.read]
  exact project_current _ _ ((U.mask (t-s)).mem _)

theorem full_estimate (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) c,
        ‖(t^2)⁻¹ • Full.remainder r t - fullJet r₀ α t‖ ≤ η := by
  by_contra! n
  let z (k : ℕ) := 1 / ((k:ℝ)+1)
  have l (k : ℕ) : z k ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold z; positivity,one_div_le_one_div_of_le zero_lt_one
      (le_add_of_nonneg_left (Nat.cast_nonneg k)) |>.trans_eq (div_one _)⟩
  have v : Tendsto z atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose α j K r t g e using fun k => n (z k) (l k)
  have b := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (fun k => (g k).1.le) (fun k => (g k).2)
  let y k := (t k)⁻¹
  have v : Tendsto y atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨b,Eventually.of_forall fun k => (g k).1⟩)
  obtain ⟨a,φ,_,i⟩ := Spectral.extract y α (fun k => inv_pos.mpr (g k).1) j v
  obtain ⟨k,w,x⟩ := ((Full.along r₀ m i (half_pos p)).and
    ((Full.term_limit r₀ m i).eventually
      (Metric.ball_mem_nhds (orbitJet r₀ a) (half_pos p)))).exists
  rw [dist_eq_norm,norm_sub_rev] at x
  have g := (norm_sub_le_norm_sub_add_norm_sub _ (orbitJet r₀ a) _).trans
    (add_le_add (w (r (φ k))) x.le)
  rw [add_halves] at g
  exact (e (φ k)).not_ge (by simpa [fullJet,orbitJet,y] using g)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
