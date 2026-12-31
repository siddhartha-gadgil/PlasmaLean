/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionEnds
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationLower

/-! # The launch current sees both exposed dipoles -/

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

theorem entry_ne (d : Loaded b W S w Λ) : entry d ≠ 0 := by
  obtain ⟨e,_,j⟩ := some_polarization d
  intro a
  let D := Sensor.rim v w Λ 1
  have u : Sensor.probe D e (entry d) = 0 := by rw [a,map_zero]
  have m (i : Fin 6) (r : i = 0 ∨ i = 2) : Sensor.probe D e (scatter d.profile.data i) = 0 := by
    have k := probe_vanishes (forward_scatter d r).along u
    simpa only [map_neg,neg_eq_zero] using k
  exact j (Prod.ext (m 0 (.inl rfl)) (m 2 (.inr rfl)))

theorem entry_visible (d : Loaded b W S w Λ) :
    Visible (entry d) (ContinuousLinearMap.id ℝ MaxwellGroup.State) :=
  Visible.of_fiber le_rfl _ (ContinuousLinearMap.id ℝ MaxwellGroup.Fiber)
    (fun _ => Eventually.of_forall fun _ => rfl) (entry_ne d)

namespace Moment

variable {i : Fin 6}

theorem packet_forward (d : Loaded b W S w Λ) (r : i = 0 ∨ i = 2)
    {f : ℝ → ℝ} (p : ∀ y > 0, 0 < f y)
    (m : MemLp (Relaxation.radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i f) 2 Species.ν) :
    Forward (entry d) (toCurrent (chargeUnit ε) b.Rₘ
      (Relaxation.radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i f)) := by
  filter_upwards [current_value d,radial_slice d.profile.data m] with z e j
  rw [e,j.2]
  exact weighted_local d.profile.data r z (initial_scale d z).1.le p j.1

theorem compare_packet (d : Loaded b W S w Λ) (r : i = 0 ∨ i = 2)
    {f g : ℝ → ℝ}
    (m : MemLp (Relaxation.radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i f) 2 Species.ν)
    (n : MemLp (Relaxation.radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i g) 2 Species.ν)
    (k : ∀ y > 0, t*g y < s*f y) :
    Forward (entry d)
      (s • toCurrent (chargeUnit ε) b.Rₘ (Relaxation.radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i f) -
       t • toCurrent (chargeUnit ε) b.Rₘ (Relaxation.radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i g)) := by
  have e {a : Preparation} (Z : Zone a c 1) (q : ℝ) (Y : Data) :
      s • Relaxation.radial Z q Y i f - t • Relaxation.radial Z q Y i g =
        Relaxation.radial Z q Y i (fun y => s*f y - t*g y) := by
    funext z
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Relaxation.radial]
    ring
  rw [← current_scale m,← current_scale n,subtract _ _ (m.const_smul s) (n.const_smul t),
    add_sub_cancel_left,e]
  apply packet_forward d r (fun y p => sub_pos.mpr (k y p))
  rw [← e]
  exact (m.const_smul s).sub (n.const_smul t)

theorem share_forward (d : Loaded b W S w Λ) (r : i = 0 ∨ i = 2) :
    Forward (entry d) (Relaxation.share d.profile.data i) :=
  packet_forward d r (fun _ _ => one_pos) (full_mem d.profile.data i)

theorem response_increase (d : Loaded b W S w Λ) (r : i = 0 ∨ i = 2) (p : 0 ≤ s) (q : s < t) :
    Forward (entry d) (Relaxation.response d.profile.data i t -
      Relaxation.response d.profile.data i s) := by
  have g := compare_packet d r (lost_mem d.profile.data i (p.trans q.le))
    (lost_mem d.profile.data i p) (s:=1) (t:=1) (fun y u => by simpa using lost_strict q u)
  simp only [one_smul] at g
  exact g

theorem response_ratio (d : Loaded b W S w Λ) (r : i = 0 ∨ i = 2)
    {z : ℝ} (j : 0 < z) (p : 0 < s) (q : s < t) :
    Forward (entry d) (s⁻¹ • Relaxation.response d.profile.data i (s*z) -
      t⁻¹ • Relaxation.response d.profile.data i (t*z)) :=
  compare_packet d r (lost_mem d.profile.data i (mul_pos p j).le)
    (lost_mem d.profile.data i (mul_pos (p.trans q) j).le)
    (fun _ v => lost_ratio j v p q)

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
