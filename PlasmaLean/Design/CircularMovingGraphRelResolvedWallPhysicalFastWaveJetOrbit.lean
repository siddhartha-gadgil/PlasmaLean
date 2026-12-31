/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetWitness

/-! # Uniform drift in the short-time fields of a fixed physical run -/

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

abbrev electricField (r : Physical d L hi α K) (n : ℕ) :=
  Species.E (r.evolution.k n) (by norm_num : (0:ℝ) ≤ 10) (r.evolution.run n).u
abbrev magneticField (r : Physical d L hi α K) (n : ℕ) :=
  Species.B (r.evolution.k n) (by norm_num : (0:ℝ) ≤ 10)
    (r.evolution.run n).D (r.evolution.run n).u
def driftAt (r : Physical d L hi α K) (n : ℕ) (t : ℝ) :=
  Angular.advect (chargeUnit ε) ((electricField r n).val t) ((magneticField r n).val t)

def transport (_d : Loaded b W S w Λ) :=
  Angular.advect (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ)

variable (d₀ : Loaded b W S w Λ) (L : ℝ) (hi : Rel.Collision.A + 7000 ≤ F)

theorem moving_near (p : 0 < η) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K} (d : Physical d₀ L hi α K), ∀ᶠ n in atTop,
      ∀ s ∈ Icc (0:ℝ) τ, ∀ t > (0:ℝ),
        Angular.Bound (driftAt d n s (moving d₀ α t) -
          transport d₀ (moving d₀ α t)) η := by
  obtain ⟨A,_,a⟩ := angular_cylinder d₀.profile.data
  obtain ⟨B,_,l⟩ := derivative_uniform d₀.profile.data
  obtain ⟨δ,q,k⟩ := advect_near (chargeUnit ε) A b.Rₘ B (magnet_cont d₀) p
  obtain ⟨τ,v,f⟩ := uniform_local_force d₀ L hi (A+1) q
  refine ⟨τ,v,?_⟩
  intro α py _ d
  filter_upwards [f d] with n g
  intro s hs t ht
  exact k _ _ (((electricField d n).diff s).continuous)
    (((magneticField d n).diff s).continuous) (g s hs) (moving d₀ α t)
    (angular_test d₀.profile.data py ht)
    (fun z e => (a (Mixed.clock α) t z e).2) (l _ py t ht.le)

theorem trial_near (h : Exposure.Profile X) (T : ℝ) (p : 0 < η) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ᶠ y : ℝ in atTop, ∀ α,
      ∀ {K} (d : Physical d₀ L hi α K), ∀ᶠ n in atTop,
      ∀ s ∈ Icc (0:ℝ) τ, ∀ u ∈ Icc (0:ℝ) T,
        Angular.Bound (y⁻¹ • X u) η ∧
        Angular.Bound (y⁻¹ • driftAt d n s (X u)) η := by
  obtain ⟨A,δ,q,C,_,j⟩ := h.drift (chargeUnit ε) (magnet_cont d₀) T
  obtain ⟨τ,v,f⟩ := uniform_local_force d₀ L hi A q
  refine ⟨τ,v,?_⟩
  filter_upwards [eventually_ge_atTop (C/η),eventually_gt_atTop 0] with y m py
  intro α _ d
  filter_upwards [f d] with n g
  intro s hs u hu
  obtain ⟨a,b⟩ := j u hu _ _ (((electricField d n).diff s).continuous)
    (((magneticField d n).diff s).continuous) (g s hs)
  have r : |y⁻¹| * C ≤ η := by
    rw [abs_of_pos (inv_pos.mpr py),inv_mul_le_iff₀ py]
    exact (div_le_iff₀ p).mp m
  exact ⟨(a.smul _).mono r,(b.smul _).mono r⟩
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
