/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetMask

/-! # The free-wave error of the small angular deficit has a vanishing Lipschitz bound -/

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

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)

namespace Moment

theorem propagated_small (p : 0 < η) :
    ∃ c > (0:ℝ), ∀ s ∈ Icc (0:ℝ) c, ∀ (i : Fin 6) (t : ℝ), 0 ≤ t →
    ‖MaxwellGroup.free t (Relaxation.response l i s) - Relaxation.response l i s‖ ≤ η*t := by
  obtain ⟨B,h,j⟩ := generators (packet_test l) zero_le_one
  let a := η/B
  have q₁ : 0 < a := div_pos p h
  obtain ⟨c,r,H⟩ := masked_small q q₁
  refine ⟨c,r,?_⟩
  intro s hs i t ht
  let G := fun z => a⁻¹ • masked q i s z
  let U := Relaxation.response l i s
  have f : ∀ z, ‖G z‖ ≤ 1 := by
    intro z
    unfold G
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr q₁).le]
    exact (mul_le_mul_of_nonneg_left (H s hs i z) (inv_pos.mpr q₁).le).trans_eq
      (inv_mul_cancel₀ q₁.ne')
  have g : ∀ᵐ x, (a⁻¹ • U) x = injection (Velocity.moment (packet l) G x) := by
    filter_upwards [Lp.coeFn_smul a⁻¹ U,packet_read l i hs.1] with x u v
    change U x = _ at v
    rw [u,Pi.smul_apply,v,← map_smul,Velocity.moment,Velocity.moment,← integral_smul]
    apply congrArg injection
    apply integral_congr_ae
    filter_upwards with z
    exact smul_comm _ _ _
  obtain ⟨V,k,b⟩ := j G ((continuous_const (y:=a⁻¹)).smul (masked_cont q i hs.1)) f _ g
  have z := (group_change k ht).trans (mul_le_mul_of_nonneg_right b ht)
  rw [free_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr q₁).le] at z
  refine (inv_mul_le_iff₀ q₁).mp z |>.trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ h.ne']

end Moment

theorem deficit_small (p : 0 < η) :
    ∃ c > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ t ≥ (0:ℝ), Angular.six α*t ≤ c → ∀ s ∈ Icc (0:ℝ) t,
      ‖MaxwellGroup.free (t-s) (Relaxation.deficit l α s) -
        Relaxation.deficit l α s‖ ≤ η*(t-s) := by
  obtain ⟨c,h,j⟩ := Moment.propagated_small l (half_pos p)
  refine ⟨c,h,?_⟩
  intro α a t _ q s i
  have m (k : Fin 6) : α k*s ∈ Icc (0:ℝ) c := by
    have b : α k ≤ Angular.six α := (le_abs_self _).trans
      ((norm_le_pi_norm α k).trans (le_max_right _ _))
    exact ⟨mul_nonneg (a k) i.1,(mul_le_mul b i.2 i.1 (zero_le_one.trans (six_one a))).trans q⟩
  rw [Relaxation.deficit,map_add,add_sub_add_comm]
  have z := sub_nonneg.mpr i.2
  exact (norm_add_le ..).trans ((add_le_add
    (j _ (m 0) _ _ z) (j _ (m 2) _ _ z)).trans_eq (by rw [← add_mul,add_halves]))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
