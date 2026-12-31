/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetPair

/-! # Degenerate directions retain the launch pressure obstruction -/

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

include d in
theorem measurable_rim (δ : ℝ) : MeasurableSet (Sensor.rim v w Λ δ) := by
  obtain ⟨_,_,h⟩ := plane_region v d.length
  exact measurableSet_Ioc.preimage (smooth_fraction h d.width).continuous.measurable

theorem probe_strict (r : Physical d L hi α K) (p : b.Q ≤ L)
    (a : 0 < δ) (n : ‖e‖ = 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Sensor.probe (Sensor.rim v w Λ δ) e (coefficient r s t) ≠ 0 :=
  probe_nonzero _ e (measurable_rim (d:=d) δ) (cold_positive r p hs ht n a)

theorem skew_identity (r : Physical d L hi α K) (D : Set Space) (e f : Space)
    (u : staticRead r D e + Onset.Skew.blend σ (rateRead d D f) = 0) :
    Sensor.probe D f (coefficient r σ (1-σ)) + Sensor.probe D e (baseline r) =
      Sensor.probe D f (baseline r) := by
  rw [← affine_probe r D f]
  change staticRead r D f + Onset.Skew.blend σ (rateRead d D f) + staticRead r D e = staticRead r D f
  rw [add_assoc,add_comm _ (staticRead r D e),u,add_zero]

theorem skew_projection (f : Space)
    (r : Physical d L hi α K) (p : b.Q ≤ L)
    (u : staticRead r D e + Onset.Skew.blend σ (rateRead d D f) = 0) :
    let Y := J.state w Λ (S (w/Λ))
    let G := LaunchStress.magnetic v w Λ
    ∀ᵐ z ∂volume.restrict D, (∀ᵐ u ∂Species.μ, launchReaction r (z,u) = 0) →
      0 = chargeUnit ε * Velocity.response (calibrated x) Y G z e -
        Reciprocal.dragSum x σ (1-σ) (Y.scale z) * ⟪f,Y.current z⟫ := by
  intro Y G
  let A := coefficient r σ (1-σ)
  let V := baseline r
  have q : ∀ᵐ z ∂volume.restrict D,
      Sensor.probe D f A z + Sensor.probe D e V z = Sensor.probe D f V z := by
    have l := Lp.coeFn_add (Sensor.probe D f A) (Sensor.probe D e V)
    rw [show Sensor.probe D f A + Sensor.probe D e V = Sensor.probe D f V from skew_identity r D e f u] at l
    exact l.symm
  filter_upwards [q,probe_ae D f A,probe_ae D e V,probe_ae D f V,
    ae_restrict_of_ae (s:=D) (Release.projection σ (1-σ) r p),
    ae_restrict_of_ae (s:=D) (launch_force r p)] with z i j a b m n h
  rw [j,a,b] at i
  unfold V A at i
  rw [m h f,n h f,n h e] at i
  unfold Y G
  linear_combination -i

theorem skew_balance (r : Physical d L hi α K) (p : b.Q ≤ L)
    (k : ∀ t ∈ Ioc (0:ℝ) η,
      h t * Reciprocal.dragSum x σ (1-σ) (cold t) = κ ∧
      g t = h t * Velocity.ZB (calibrated x) (cold t))
    (f : Space)
    (o : ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc (0:ℝ) η →
      ∀ᵐ u ∂Species.μ, launchReaction r (z,u) = 0)

    (l : η ≤ δ)
    (n : rateRead d (Sensor.rim v w Λ δ) e = 0)
    (a : staticRead r (Sensor.rim v w Λ δ) e +
      Onset.Skew.blend σ (rateRead d (Sensor.rim v w Λ δ) f) = 0) :
    let Y := J.state w Λ (S (w/Λ))
    let P := stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e
    let Q := Velocity.stress (calibrated x) Y e
    let j := fun z => (κ/chargeUnit ε) • Y.current z
    let θ := fraction w (expand Λ (outsideRegion v))
    ∀ᵐ z, θ z ∈ Ioc 0 η →
      ⟪e,j z⟫ = 0 ∧ g (θ z) * fieldDiv P z - h (θ z) * fieldDiv Q z = ⟪f,j z⟫ := by
  intro Y P Q j θ
  obtain ⟨y,u⟩ := exists_current d
  have q := (current_active d.profile.data y u).1
  have c := mixed_kernel d (Sensor.rim v w Λ δ) e (σ:=0) ⟨le_rfl,zero_le_one⟩
    (by simp [n,Onset.Skew.blend])
  have t := (ae_restrict_iff' (measurable_rim (d:=d) δ)).mp c
  have h₁ := (ae_restrict_iff' (measurable_rim (d:=d) δ)).mp
    (skew_projection (Sensor.rim v w Λ δ) e f r p a)
  filter_upwards [t,h₁,o] with z i j₀ b m
  have k₀ : z ∈ Sensor.rim v w Λ δ := ⟨m.1,m.2.trans l⟩
  have o₀ := j₀ k₀ (b m)
  rw [Velocity.response,← pressure_equation (d:=d) m.1] at o₀
  unfold j
  rw [real_inner_smul_right,real_inner_smul_right]
  exact ⟨by rw [show ⟪e,Y.current z⟫ = 0 from i k₀,mul_zero],scalar_balance q o₀ (k _ m).1 (k _ m).2⟩

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
