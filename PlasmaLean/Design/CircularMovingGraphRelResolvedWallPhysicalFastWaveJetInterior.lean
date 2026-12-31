/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetBalance

/-! # Uniform pointwise relative precision outside a fixed rim -/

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

open Onset.Relaxation
namespace Interior
variable {D : Matched.Seed} {j y : Space} {m l a δ : ℝ}

theorem warm (d : Loaded b W S w Λ) (h : δ ∈ Ioc (0:ℝ) 1)
    {z : Space} (k : z ∉ Sensor.rim v w Λ δ) :
    ∃ r ∈ Icc δ 1, (J.state w Λ (S (w/Λ))).scale z = cold r := by
  let θ := fraction w (expand Λ (outsideRegion v)) z
  have a : θ ∈ Icc (0:ℝ) 1 := Mollifier.range d.width _ z
  change ∃ r ∈ Icc δ 1, cold θ = cold r
  rcases a.1.eq_or_lt with q|q
  · exact ⟨1,⟨h.2,le_rfl⟩,by rw [← q,cold_zero,cold_high (by norm_num : (1:ℝ)/2 ≤ 1)]⟩
  exact ⟨θ,⟨(lt_of_not_ge (fun t : δ ≥ θ => k ⟨q,t⟩)).le,a.2⟩,rfl⟩

theorem signal (d : Loaded b W S w Λ) (h : δ ∈ Ioc (0:ℝ) 1) (p : 0 < η) :
    ∃ c > (0:ℝ), ∀ i : Fin 6, i = 0 ∨ i = 2 → ∀ s ∈ Ioc (0:ℝ) c, ∀ᵐ z,
      z ∉ Sensor.rim v w Λ δ → ∀ e : Space,
      ‖⟪e,readE ((s⁻¹ • Relaxation.response d.profile.data i s + scatter d.profile.data i) z)⟫‖ ≤
        η * ‖⟪e,readE (scatter d.profile.data i z)⟫‖ := by
  obtain ⟨a,u,k⟩ := lag_relative _ (deuterium x) h p
  obtain ⟨b,t,l⟩ := lag_relative _ (electrons x) h p
  obtain ⟨z,m⟩ := exists_current d
  have q := (current_active d.profile.data z m).1
  refine ⟨min a b,lt_min u t,?_⟩
  intro i j s g
  let P := Relaxation.response d.profile.data i s
  filter_upwards [Lp.coeFn_add (s⁻¹ • P) (scatter d.profile.data i),
    Lp.coeFn_smul s⁻¹ P,radial_slice d.profile.data (lost_mem d.profile.data i g.1.le),
    scatter_ae d.profile.data i] with y b₁ b₂ b₃ b₄ n e
  obtain ⟨r,ar,er⟩ := warm d h n
  change ‖⟪e,readE ((s⁻¹ • P + scatter d.profile.data i) y)⟫‖ ≤ _
  rw [b₁,Pi.add_apply,b₂,Pi.smul_apply,show P y = _ from b₃.2,b₄]
  rcases j with rfl|rfl
  · exact balance_test d.profile.data (deuterium x) (kernel_D q y) b₃.1
      (by rw [er]; exact k s (Ioc_subset_Ioc_right (min_le_left ..) g) r ar) e
  exact balance_test d.profile.data (electrons x) (kernel_e q y) b₃.1
    (by rw [er]; exact l s (Ioc_subset_Ioc_right (min_le_right ..) g) r ar) e

end Interior

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
