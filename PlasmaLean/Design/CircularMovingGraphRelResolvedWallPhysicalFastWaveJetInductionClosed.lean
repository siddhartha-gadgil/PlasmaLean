/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionPhysical

/-! # Maxwell graph at the two ends of a dipole exposure -/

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
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

theorem top_read (i : Fin 6) :
    ∀ᵐ x, Relaxation.share l i x =
      injection (Velocity.moment (packet l) (speed q i ⊤) x) := by
  have c := packet_test l
  filter_upwards [toCurrent_eq q R (full_mem l i)] with x z
  have m : Integrable (fun p => packet l (x,p) • speed q i ⊤ p) Species.μ := by
    apply ((c.continuous.comp (continuous_const.prodMk continuous_id)).smul
      (speed_fixed q i ⊤)).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (c.compact.isCompact.image continuous_snd)
    intro p n
    have v : (x,p) ∉ tsupport (packet l) := fun j => n ⟨_,j,rfl⟩
    change packet l (x,p) • speed q i ⊤ p = 0
    rw [image_eq_zero_of_notMem_tsupport v,zero_smul]
  rw [Relaxation.share,z,Velocity.moment,← injection.integral_comp_comm m,currentPart]
  apply integral_congr_ae
  filter_upwards with p
  by_cases k : p.2 = 0
  · rcases p with ⟨j,r⟩
    change r = 0 at k
    subst r
    rw [radial_cut l,speed,base_zero,smul_zero,smul_zero,map_zero,
      ← base_eq,base_zero,map_zero,smul_zero]
  have y : 0 < 2/‖p.2‖^3 := by have := norm_pos_iff.mpr k; positivity
  rw [radial_cut l,speed,ENNReal.mul_top (ENNReal.ofReal_pos.mpr y).ne',
    Spectral.Full.decay,ite_eq_left rfl,map_smul,map_smul,base_eq,
    smul_smul,Relaxation.radial,packet,sub_zero,mul_one]
  ring_nf

def relaxed (i : Fin 6) (u : ℝ≥0∞) :=
  if u = ⊤ then Relaxation.share l i else Relaxation.response l i u.toReal

theorem relaxed_graph (i : Fin 6) (u : ℝ≥0∞) :
    Graph (relaxed l i u) (induced l i u) := by
  by_cases a : u = ⊤
  · subst u
    rw [relaxed,ite_eq_left rfl]
    have k : HasCompactSupport (impressed (packet l) q i ⊤) :=
      ((packet_test l).compact.isCompact.image continuous_fst).of_isClosed_subset
        (isClosed_tsupport _) (impressed_support (packet_test l) q i _)
    exact classical_graph (impressed_diff (packet_test l) q i _) k (top_read l i)
      (induced_ae _ _ _)
  rw [relaxed,ite_eq_right a]
  simpa only [ENNReal.ofReal_toReal a] using
    induced_graph l i (show 0 ≤ u.toReal from ENNReal.toReal_nonneg)

theorem induced_zero (i : Fin 6) : induced l i 0 = 0 := by
  have k := (relaxed_graph l i 0).derivative 0
  simp only [relaxed,ENNReal.zero_ne_top,ite_false,ENNReal.toReal_zero,
    response_zero,map_zero,free_zero] at k
  exact k.unique (hasDerivAt_const _ _)

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
