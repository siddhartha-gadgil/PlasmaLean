/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionProfile

/-! # Uniform electromagnetic launch formula at all exposure scales -/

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


open Spectral.Full (realTime)

/-- The leading term is the exact electric angular average from the
two release dipoles. The next coefficient is continuous on the full
extended exposure cube and reads only four coordinates. -/
theorem two_term (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) c,
      ‖actual r t - field v d.width d.length -
        (transient d α t + t^2 • secondJet r₀ (realTime α t))‖ ≤ η*t^2 := by
  obtain ⟨s,i,k⟩ := full_law r₀ m (half_pos p)
  obtain ⟨u,j,w⟩ := dipoles_law d (half_pos p)
  refine ⟨min s u,⟨lt_min i.1 j.1,(min_le_left ..).trans i.2⟩,?_⟩
  intro α n K r t q
  have a := k α n r t (Ioc_subset_Ioc_right (min_le_left ..) q)
  have b := w α n t (Ioc_subset_Ioc_right (min_le_right ..) q)
  rw [secondJet,cubeJet_real,smul_add]
  rw [fullIncrement] at a
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Spectral.Full.dipoles d α t + t^2 • fullJet r₀ α t) _).trans
      ((add_le_add a ?_).trans_eq (by rw [← add_mul,add_halves]))
  rw [add_comm (t^2 • fullJet r₀ α t),← add_assoc _ _ (t^2 • fullJet r₀ α t),
    add_sub_add_right_eq_sub]
  exact b

theorem joint_exposures {ι : Type*} {f : Filter ι}
    {A : ι → Fin 6 → ℝ} {R T : ι → ℝ} {U : Fin 6 → ℝ≥0∞}
    (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L)
    (r : ∀ i, Physical d L hi (A i) (R i)) (h : ∀ i j, 0 ≤ A i j)
    (small : Tendsto T f (𝓝[>] 0))
    (j : ∀ k : Fin 6, k ≠ 3 → k ≠ 5 →
      Tendsto (fun i => ENNReal.ofReal (A i k*T i)) f (𝓝 (U k))) :
    Tendsto (fun i => (T i^2)⁻¹ • regular (r i) (T i)) f (𝓝 (secondJet r₀ U)) := by
  let z i k := if k = 3 ∨ k = 5 then U k else realTime (A i) (T i) k
  have l : Tendsto z f (𝓝 U) := by
    rw [tendsto_pi_nhds]
    intro k
    by_cases e : k = 3 ∨ k = 5
    · simp only [z,ite_eq_left e]
      exact tendsto_const_nhds
    simp only [z,ite_eq_right e]
    exact j _ (by tauto) (by tauto)
  have g := (secondJet_cont r₀ m).continuousAt.tendsto.comp l
  have e : Tendsto (fun i => (T i^2)⁻¹ • regular (r i) (T i) - secondJet r₀ (z i))
      f (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η y
    obtain ⟨c,u,k⟩ := two_term r₀ m (half_pos y)
    filter_upwards [small.eventually (Ioc_mem_nhdsGT u.1)] with i p
    have q : secondJet r₀ (z i) = secondJet r₀ (realTime (A i) (T i)) :=
      secondJet_four r₀ m fun k a b => by simp [z,a,b]
    have v := k _ (h i) (r i) _ p
    have w : 0 < T i ^ 2 := pow_pos p.1 _
    rw [dist_zero_right,q]
    refine lt_of_le_of_lt ?_ (half_lt_self y)
    apply (mul_le_mul_iff_right₀ w).mp
    nth_rw 1 [← Real.norm_of_nonneg w.le]
    rw [← norm_smul,smul_sub,smul_inv_smul₀ w.ne',
      regular,sub_sub,mul_comm]
    exact v
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using e.add g

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
