/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassPositive

/-! # Choice of a transverse momentum ball with a positive all-time occupation coefficient -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage


variable {k : Preparation}

/-- A momentum ball separated from zero, with a positive uniform normal
speed and positive time-integrated number density. The choice depends
on the homogeneous zone and direction, independently of the vessel size,
angular strength, and the phase-law realization. -/
structure Band (x : Zone k c 1) (j : PulseSpecies) (n : Space) where
  centre : Space
  radius : ℝ
  κ : ℝ
  ε : ℝ
  M : ℝ
  radius_pos : 0 < radius
  positive : 0 < κ
  tolerance : 0 < ε
  edge : 0 < M
  transverse : ∀ p ∈ ball centre radius, ∀ m : Space, dist m n < ε →
    κ ≤ |⟪SI.speed (position j) p,m⟫| ∧ κ ≤ ‖p‖ ∧ ‖p‖ ≤ M
  mass : ENNReal.ofReal κ ≤ ∫⁻ t in I, Gross.phase x (position j) t (ball centre radius)


theorem tube (i : Fin 4) (p n : Space) (h : ⟪SI.speed i p,n⟫ ≠ 0) :
    ∃ δ b M : ℝ, 0 < δ ∧ 0 < b ∧ 0 < M ∧ ∀ z ∈ ball p δ,
      ∀ m : Space, dist m n < δ → b ≤ |⟪SI.speed i z,m⟫| ∧ b ≤ ‖z‖ ∧ ‖z‖ ≤ M := by
  have e : p ≠ 0 := by
    intro g
    exact h (by simp [g,SI.speed,Cuts.Capped.speedField])
  have q : 0 < ‖p‖ := norm_pos_iff.mpr e
  let u := |⟪SI.speed i p,n⟫|
  have r : 0 < u := abs_pos.mpr h
  have cv : Continuous (SI.speed i) :=
    (continuous_const (y:=SI.light)).smul (Cuts.Capped.speed_smooth (SI.rest_pos i)).continuous
  have cw : Continuous (fun z : Space × Space => |⟪SI.speed i z.1,z.2⟫|) :=
    ((cv.comp continuous_fst).inner continuous_snd).abs
  have cp : Continuous (fun z : Space × Space => ‖z.1‖) := continuous_fst.norm
  have a : ∀ᶠ z : Space × Space in 𝓝 (p,n),
      u/2 < |⟪SI.speed i z.1,z.2⟫| ∧ ‖p‖/2 < ‖z.1‖ ∧ ‖z.1‖ < ‖p‖+1 :=
    ((cw.continuousAt (x:=(p,n))).eventually (lt_mem_nhds (half_lt_self r))).and
      (((cp.continuousAt (x:=(p,n))).eventually (lt_mem_nhds (half_lt_self q))).and
        ((cp.continuousAt (x:=(p,n))).eventually (gt_mem_nhds (lt_add_one _))))
  obtain ⟨δ,pδ,g⟩ := Metric.eventually_nhds_iff.mp a

  refine ⟨δ,min (u/2) (‖p‖/2),‖p‖+1,pδ,lt_min (half_pos r) (half_pos q),
    add_pos q zero_lt_one,?_⟩
  intro z hz m hm
  obtain ⟨a,l,r⟩ := g (y:=(z,m)) (by rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hz) hm)
  exact ⟨(min_le_left _ _).trans a.le,(min_le_right _ _).trans l.le,r.le⟩

theorem exists_band (x : Zone k c 1) (j : PulseSpecies) (hn : n ≠ 0) :
    Nonempty (Band x j n) := by
  obtain ⟨p,hp,h⟩ := Gross.present_normal x j hn

  obtain ⟨δ,b,R,pδ,pb,pR,g⟩ := tube (position j) p n h
  obtain ⟨V,_,pV,m⟩ := ENNReal.lt_iff_exists_real_btwn.mp (mass_pos x (position j) hp pδ)
  refine ⟨⟨p,δ,min V b,δ,R,pδ,lt_min (ENNReal.ofReal_pos.mp pV) pb,pδ,pR,?_,?_⟩⟩
  · intro z hz w hw
    obtain ⟨a,l,r⟩ := g z hz w hw
    exact ⟨(min_le_right V b).trans a,(min_le_right V b).trans l,r⟩
  exact (ENNReal.ofReal_le_ofReal (min_le_left V b)).trans m.le

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
