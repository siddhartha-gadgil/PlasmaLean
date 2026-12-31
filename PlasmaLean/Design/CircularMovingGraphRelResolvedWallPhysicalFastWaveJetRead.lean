/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetKernel

/-! # Uniform linearization of a single angular channel in a fixed detector -/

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


open Onset.Relaxation
variable {i : Fin 6}

theorem forward_scatter (d : Loaded b W S w Λ) (r : i = 0 ∨ i = 2) :
    Forward (entry d) (-scatter d.profile.data i) := by
  have a : Opposed (entry d) (scatter d.profile.data i) := by
    rcases r with rfl|rfl
    · exact (opposed d).1
    exact (opposed d).2
  filter_upwards [a,Lp.coeFn_neg (scatter d.profile.data i)] with z u h
  obtain ⟨v,p,j⟩ := u
  exact ⟨v,p,by rw [h,Pi.neg_apply,j,neg_neg]⟩

theorem forward_response (d : Loaded b W S w Λ) (r : i = 0 ∨ i = 2) (h : 0 < s) :
    Forward (entry d) (Relaxation.response d.profile.data i s) := by
  filter_upwards [current_value d,radial_slice d.profile.data (lost_mem d.profile.data i h.le)]
    with z e j
  rw [e,Relaxation.response,j.2]
  apply weighted_local d.profile.data r z (initial_scale d z).1.le _ j.1
  intro t p
  simpa only [Relaxation.lost,mul_zero,Real.exp_zero,sub_self] using lost_strict h p

theorem slope_kernel (d : Loaded b W S w Λ) (r : i = 0 ∨ i = 2) (p : 0 < s)
    (g : Sensor.probe D e (Relaxation.slope d.profile.data i) = 0) :
    Sensor.probe D e (s⁻¹ • Relaxation.average d.profile.data i s) = 0 := by
  have a : Sensor.probe D e (-scatter d.profile.data i) = 0 := by
    rw [Relaxation.slope,map_smul] at g
    exact (smul_eq_zero.mp g).resolve_left (by norm_num)
  have b : Sensor.probe D e (entry d) = 0 := by
    apply Lp.ext
    filter_upwards [probe_ae D e (entry d),probe_ae D e (-scatter d.profile.data i),
      Lp.coeFn_zero ℝ 2 (volume.restrict D),
      ae_restrict_of_ae (forward_scatter d r)] with z k l w o
    obtain ⟨t,h,v⟩ := o
    rw [a,w,Pi.zero_apply,v,map_smul,real_inner_smul_right] at l
    exact k.trans (((mul_eq_zero.mp l.symm).resolve_left h.ne').trans w.symm)
  apply probe_vanishes _ b
  apply Along.smul _ (inv_pos.mpr p).le
  apply along_average (interval d.profile.data i p.le zero_le_one)
  intro x u
  exact (forward_response d r (mul_pos p u.1)).along

theorem slope_relative (d : Loaded b W S w Λ) (r : i = 0 ∨ i = 2) (p : 0 < η) :
    ∃ c > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) c, ∀ e : Space,
      ‖Sensor.probe D e (s⁻¹ • Relaxation.average d.profile.data i s -
        Relaxation.slope d.profile.data i)‖ ≤
      η * ‖Sensor.probe D e (Relaxation.slope d.profile.data i)‖ := by
  have j := (probeFamily D).flip.continuous.continuousAt.tendsto.comp
    (small_slope d.profile.data i)
  obtain ⟨c,q,k⟩ := uniform_kernel j (fun _ a e h => slope_kernel D e d r a h) p
  exact ⟨c,q,fun s h e => by rw [map_sub]; exact k s h e⟩

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
