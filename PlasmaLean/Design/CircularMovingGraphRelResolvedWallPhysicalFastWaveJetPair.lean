/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetPlane
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewPrice

/-! # Direction and rate response maps for the physical release -/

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

theorem current_value (d : Loaded b W S w Λ) :
    ∀ᵐ z, entry d z = electricMap ((J.state w Λ (S (w/Λ))).current z) := by
  filter_upwards [entry_ae d] with z i
  exact i.trans (congrArg electricMap (J.physical_source _ d.width d.length z).symm)

theorem opposed (d : Loaded b W S w Λ) :
    Opposed (entry d) (scatter d.profile.data 0) ∧
      Opposed (entry d) (scatter d.profile.data 2) := by
  apply eventually_and.mp
  filter_upwards [current_value d,scatter_ae d.profile.data 0,scatter_ae d.profile.data 2]
    with z i g h
  rw [i,g,h]
  have n : 0 ≤ (J.state w Λ (S (w/Λ))).scale z := by
    simp only [Gaps.state,Sources.data,cold]
    positivity
  exact dipoles_oppose d.profile.data z n

def staticRead (r : Physical d L hi α K) (D : Set Space) : Space →L[ℝ] Readout D :=
  (probeFamily D).flip (baseline r)

def rateRead (d : Loaded b W S w Λ) (D : Set Space) : Space →L[ℝ] Readout D × Readout D :=
  ((probeFamily D).flip (scatter d.profile.data 0)).prod
    ((probeFamily D).flip (scatter d.profile.data 2))

theorem affine_probe (r : Physical d L hi α K) (D : Set Space) (e : Space) (s t : ℝ) :
    staticRead r D e + (s • (rateRead d D e).1 + t • (rateRead d D e).2) =
      Sensor.probe D e (coefficient r s t) := by
  rw [coefficient,map_add,map_add,map_smul,map_smul,add_comm]
  rfl

theorem pair_ae (d : Loaded b W S w Λ) (D : Set Space) (e : Space) :
    let Y := J.state w Λ (S (w/Λ))
    ∀ᵐ z ∂volume.restrict D, ∃ a > (0:ℝ), ∃ b > (0:ℝ),
      (rateRead d D e).1 z = -(a*⟪e,Y.current z⟫) ∧
      (rateRead d D e).2 z = -(b*⟪e,Y.current z⟫) := by
  intro Y
  obtain ⟨u,v⟩ := opposed d
  filter_upwards [probe_ae D e (scatter d.profile.data 0),probe_ae D e (scatter d.profile.data 2),
    ae_restrict_of_ae (s:=D) (current_value d),ae_restrict_of_ae (s:=D) u,
    ae_restrict_of_ae (s:=D) v] with z h k p i j
  obtain ⟨a,r,i⟩ := i
  obtain ⟨b,s,j⟩ := j
  rw [i,p,map_neg,map_smul,read_source,inner_neg_right,real_inner_smul_right] at h
  rw [j,p,map_neg,map_smul,read_source,inner_neg_right,real_inner_smul_right] at k
  exact ⟨a,r,b,s,h,k⟩

theorem mixed_kernel (d : Loaded b W S w Λ) (D : Set Space) (e : Space)
    (i : σ ∈ Icc (0:ℝ) 1) (g : Onset.Skew.blend σ (rateRead d D e) = 0) :
    let Y := J.state w Λ (S (w/Λ))
    ∀ᵐ z ∂volume.restrict D, ⟪e,Y.current z⟫ = 0 := by
  intro Y
  let T := rateRead d D e
  have f : ∀ᵐ z ∂volume.restrict D, (Onset.Skew.blend σ T) z = 0 := by
    rw [show Onset.Skew.blend σ T = 0 from g]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [f,pair_ae d D e,Lp.coeFn_add (σ • T.1) ((1-σ) • T.2),
    Lp.coeFn_smul σ T.1,Lp.coeFn_smul (1-σ) T.2] with z o h u v w
  obtain ⟨a,p,b,q,l,m⟩ := h
  change T.1 z = _ at l
  change T.2 z = _ at m
  rw [Onset.Skew.blend,u,Pi.add_apply,v,w,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,l,m] at o
  apply (mul_eq_zero.mp (show (σ*a + (1-σ)*b) * ⟪e,Y.current z⟫ = 0 by
    linear_combination -o)).resolve_left (mix_positive i p q).ne'

theorem pair_pure (d : Loaded b W S w Λ) (D : Set Space) (e : Space)
    (i : σ ∈ Icc (0:ℝ) 1) (g : Onset.Skew.blend σ (rateRead d D e) = 0) :
    rateRead d D e = 0 := by
  have h := mixed_kernel d D e i g
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [pair_ae d D e,h,Lp.coeFn_zero ℝ 2 (volume.restrict D)] with z j u v
    obtain ⟨_,_,_,_,n,_⟩ := j
    rw [u,mul_zero,neg_zero] at n
    exact n.trans v.symm
  apply Lp.ext
  filter_upwards [pair_ae d D e,h,Lp.coeFn_zero ℝ 2 (volume.restrict D)] with z j u v
  obtain ⟨_,_,_,_,_,n⟩ := j
  rw [u,mul_zero,neg_zero] at n
  exact n.trans v.symm

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
