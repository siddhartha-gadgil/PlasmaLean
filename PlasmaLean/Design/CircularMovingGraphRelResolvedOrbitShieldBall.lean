/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitVisitors

/-! # Physical radius already required by protected launch geometry -/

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


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

theorem interior_ball {Z : Set Space} {a : Space} {u : ℝ} (p : 0 ≤ u) (m : a ∈ Z)
    (n : ∀ z ∈ closedBall a u, z ∉ frontier Z) :
    closedBall a u ⊆ Z := by
  intro y i
  have j : a ∈ closedBall a u := mem_closedBall_self p
  have e : closedBall a u ⊆ interior Z ∪ (closure Z)ᶜ := by
    intro z l
    by_cases h : z ∈ closure Z
    · exact Or.inl (by by_contra t; exact n z l ⟨h,t⟩)
    exact Or.inr h
  by_contra h
  have b : y ∈ (closure Z)ᶜ := (e i).resolve_left fun r => h (interior_subset r)
  have c : a ∈ interior Z := (e j).resolve_right fun r => r (subset_closure m)
  obtain ⟨z,_,k,l⟩ := (convex_closedBall a u).isPreconnected
    (interior Z) (closure Z)ᶜ isOpen_interior isClosed_closure.isOpen_compl e
    ⟨a,j,c⟩ ⟨y,i,b⟩
  exact l (subset_closure (interior_subset k))

theorem shield_ball {a : Space} (p : 0 < Λ) (u : a ∈ shieldInner v W w Λ) :
    closedBall a 23 ⊆ scaledInner v.v Λ := by
  refine interior_ball (by norm_num) u.1 ?_
  intro z i k
  have q := modified_faces (w:=w) (v:=v) p W (Or.inl k)
  exact u.2 (mem_cthickening_of_dist_le _ z _ _ q
    (by rw [dist_comm]; exact mem_closedBall.mp i))

theorem physical_ball {a : Space} (p : 0 < Λ) (u : a ∈ shieldInner v W w Λ) :
    closedBall (SI.light • a) (SI.light * 23) ⊆
      Gross.region (inside v) (SI.light*Λ) := by
  rw [Gross.region,Dilation.scaled_region (mul_pos light_pos p)]
  intro z i
  change Dilation.back (SI.light*Λ) z ∈ inside v
  rw [← CompleteRun.scale_back]
  apply shield_ball p u
  apply mem_closedBall.mpr
  have e : SI.light⁻¹ • (SI.light • a) = a := inv_smul_smul₀ light_pos.ne' _
  rw [← e,Spatial.back,dist_smul₀,norm_inv,Real.norm_of_nonneg light_pos.le,
    inv_mul_le_iff₀ light_pos]
  exact mem_closedBall.mp i

theorem geometry_radius (h : d.Preserved y r.cells) {a : Space} {ρ : ℝ}
    (s : Gross.region (inside v) (SI.light*Λ) ⊆ closedBall a ρ) :
    6895226534 ≤ ρ := by
  have m := h.clear.first (mem_range_self (0:Plane))
  have z := (physical_ball d.length m).trans s
  have p : 0 ≤ SI.light * 23 := mul_nonneg light_pos.le (by norm_num)
  have g := mem_closedBall.mp (z (mem_closedBall_self p))
  have k := (Metric.diam_mono z isBounded_closedBall).trans
    (Metric.diam_closedBall (dist_nonneg.trans g))
  rw [Metric.diam_closedBall_eq _ p] at k
  unfold SI.light at k
  linarith only [k]

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
