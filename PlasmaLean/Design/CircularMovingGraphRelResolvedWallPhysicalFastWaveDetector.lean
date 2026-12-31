/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveHuygens

/-! # Bounded physical detectors after the last source sphere -/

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


open MaxwellGroup.Kirchhoff WaveZone Discrepancy.Exterior

variable {U V A B : MaxwellGroup.State} {D : Set Space} {f : Space → Space}

/-- This set is open by compactness of the source. There is no need for
a prescribed positive gap from the front, even on a growing detector. -/
def behind (j : Space → Space) (t : ℝ) : Set Space :=
  {x | ∀ z ∈ tsupport j, dist z x < t}

theorem behind_open {j : Space → Space} (h : HasCompactSupport j) (t : ℝ) :
    IsOpen (behind j t) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact h.isCompact.eventually_forall_of_forall_eventually
    (P:=fun x z => dist z x < t) (fun z hz =>
      (continuous_snd.dist continuous_fst).continuousAt.eventually
        (gt_mem_nhds (hx z hz)))

theorem compact_curl (d : Loaded b W S w Λ) :
    HasCompactSupport (fieldCurl (Traces.physical v w Λ)) := by
  apply HasCompactSupport.intro (compact_enclosure v w d.length)
  intro z hz
  exact physical_off d.width d.length u (fun j => hz (faces_subset j))

/-- SI positions that have passed their final source sphere at physical
time t in seconds. The distance in this definition is a light travel time. -/
def cleared (_d : Loaded b W S w Λ) (t : ℝ) : Set Space :=
  Spatial.back ⁻¹' behind (fieldCurl (Traces.physical v w Λ)) t

theorem cleared_open (d : Loaded b W S w Λ) (t : ℝ) : IsOpen (cleared d t) := by
  exact (behind_open (compact_curl d) t).preimage (show Continuous Spatial.back by
    unfold Spatial.back
    fun_prop)

theorem cleared_mono (d : Loaded b W S w Λ) (h : t ≤ s) :
    cleared d t ⊆ cleared d s :=
  fun _ i z n => (i z n).trans_le h

/-- Every bounded detector clears eventually for the free wave, possibly
later than the calibrated ten second interval for the plasma. -/
theorem bounded_clears (d : Loaded b W S w Λ) (h : Bornology.IsBounded D) :
    ∃ T > (0:ℝ), D ⊆ cleared d T := by
  obtain ⟨R,r,m⟩ := h.exists_pos_norm_le
  obtain ⟨B,q,l⟩ := (compact_curl d).isCompact.isBounded.exists_pos_norm_le
  refine ⟨B + ‖SI.light⁻¹‖*R + 1, by positivity,?_⟩
  intro x i z k
  refine (dist_le_norm_add_norm _ _).trans_lt ?_
  rw [Spatial.back,norm_smul]
  exact (add_le_add (l z k) (mul_le_mul_of_nonneg_left
    (m x i) (norm_nonneg _))).trans_lt (lt_add_one _)

theorem cleared_free (d : Loaded b W S w Λ) (p : 0 ≤ t) :
    ∀ᵐ z ∂volume.restrict (cleared d t), electric d t z = 0 ∧ magnetic d t z = 0 := by
  have a := behind_open (compact_curl d) t
  have m : Passed (fieldCurl (Traces.physical v w Λ))
      (behind (fieldCurl (Traces.physical v w Λ)) t) t :=
    fun _ i z n => i z (subset_closure n)
  have h : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  apply (ae_restrict_iff' (cleared_open d t).measurableSet).mpr
  filter_upwards [h.ae (huygens d a m p)] with z y i
  obtain ⟨q,n⟩ := y i
  rw [electric,magnetic,q,n,smul_zero,smul_zero]
  exact ⟨rfl,rfl⟩

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
