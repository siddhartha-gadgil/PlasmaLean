/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftLocalData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSliceSteps

/-! # Linear lower volume of the active portion of a regular transition -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l C : ℝ}
    {Q : Fin 4 → Measure Book}

variable {A R : Set Space}

open Orbit.Magnetic

variable {G V : Set Space}

/-- Every sufficiently thin transition strip contains a patch of comparable
volume where the cutoff has full strength, in any prescribed neighborhood. -/
theorem Local.lower (l : Local U G) (o : IsOpen V) (j : l.origin ∈ V) :
    ∃ a > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ A : Set Space, MeasurableSet A ∧ A ⊆ V ∧
      (∀ x ∈ A, l.ζ x = 1 ∧ |l.φ x| ≤ δ / 8) ∧ a * δ ≤ volume.real A := by
  obtain ⟨r,p,w⟩ := nhds_basis_ball.mem_iff.mp
    (inter_mem (o.mem_nhds j) (show {z | l.ζ z = 1} ∈ 𝓝 l.origin from l.one))
  obtain ⟨c,q,h,u,t⟩ := Passage.slice_lower l.smooth l.zero l.regular
    isOpen_ball (mem_ball_self p)
  obtain ⟨D,d,step⟩ := Passage.smooth_steps
  refine ⟨c/(8*D),by positivity,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds u)] with δ a b
  have e : 0 < δ/8 := div_pos a (by norm_num)
  have i : δ/8 ≤ h := by linarith [show δ < h from b]
  obtain ⟨ψ,s,n,lo,hi,v,bound⟩ := step _ e
  have z := t ψ s n (fun _ y => lo _ (y.trans (neg_le_neg i))) (fun _ y => hi _ (i.trans y))
  let A := ball l.origin r ∩ {x | |l.φ x| ≤ δ/8}
  have m : MeasurableSet A := measurableSet_ball.inter
    (measurableSet_le l.smooth.continuous.abs.measurable measurable_const)
  have g : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  refine ⟨A,m,fun _ h => (w h.1).1,fun _ h => ⟨(w h.1).2,h.2⟩,?_⟩
  have v₀ : ENNReal.ofReal c ≤ ENNReal.ofReal (D/(δ/8)) * volume A := by
    rw [← lintegral_indicator_const m]
    refine z.trans ?_
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ ball l.origin r
    · rw [indicator_of_mem hx]
      by_cases f : |l.φ x| ≤ δ/8
      · rw [indicator_of_mem (show x ∈ A from ⟨hx,f⟩)]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' e).mpr (bound _))
      rw [indicator_of_notMem (show x ∉ A from fun k => f k.2)]
      have dz : deriv ψ (l.φ x) = 0 := by
        rcases lt_or_ge (l.φ x) (-(δ/8)) with a|a
        · have g : IsLocalMin ψ (l.φ x) := by
            filter_upwards with y
            rw [lo _ a.le]
            exact (v y).1
          exact g.deriv_eq_zero
        have g : IsLocalMax ψ (l.φ x) := by
          filter_upwards with y
          rw [hi _ (le_of_not_gt fun p => f (abs_le.mpr ⟨a,p.le⟩))]
          exact (v y).2
        exact g.deriv_eq_zero
      simp [dz]
    · simp [hx]
  have j := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top g) v₀
  rw [ENNReal.toReal_ofReal q.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg d.le e.le)] at j
  rw [measureReal_def]
  change 0 < δ at a
  field_simp at j ⊢
  exact j

end Shift
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
