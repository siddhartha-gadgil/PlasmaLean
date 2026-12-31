/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveReading
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningCurrent

/-! # Composite wave limit with arbitrary neutron scattering -/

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

/-- A threshold for the two active dipoles suffices for saturation. -/
theorem settle_active (d : Loaded b W S w Λ) (q : 0 < s) (p : 0 < η) :
    ∃ N > (0:ℝ), ∀ α : Fin 6 → ℝ, N ≤ α 0 → N ≤ α 2 →
    ∀ t ≥ s, min 1 ((α 0+α 2)*t) = 1 ∧
      ‖Relaxation.profile d.profile.data (α 0*t) (α 2*t) - entry d‖ ≤ η := by
  obtain ⟨a,g⟩ := mem_atTop_sets.mp (settle d q p)
  refine ⟨max 1 (max (a 0) (a 2)),lt_max_of_lt_left zero_lt_one,?_⟩
  intro α i j
  let β : Fin 6 → ℝ := fun k => if k = 0 ∨ k = 2 then α k else a k
  have k : a ≤ β := by
    intro y
    unfold β
    split
    next h =>
      rcases h with rfl | rfl
      · exact (le_max_left ..).trans ((le_max_right ..).trans i)
      exact (le_max_right ..).trans ((le_max_right ..).trans j)
    exact le_rfl
  intro t l
  simpa only [β,ite_true,or_true,true_or] using g β k t l

/-- The neutral rate may stay bounded, vanish, or vary on a different
scale than all five charged rates. -/
theorem charged_matched (h : Chamber d L hi) (f : Charged.Controlled d L hi) (p : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K),
      ∀ t ∈ Icc (0:ℝ) 10, ‖actual r t - composite d α t‖ ≤ η * scaleTime α t := by
  obtain ⟨N,n,s,j,g⟩ := nearby d h.room.le hi p
  obtain ⟨B,_,a⟩ := settle_active d j.1 (half_pos p)
  obtain ⟨A,_,l⟩ := charged_all_time h f (mul_pos j.1 (half_pos p))
  refine ⟨max N (max B A),lt_max_of_lt_left n,?_⟩
  intro α u k K r t i
  have v : max N (max B A) ≤ α 0 := k 0 (by norm_num)
  rcases i.1.eq_or_lt with e|e
  · rw [← e]
    simp [actual,composite,scaleTime,forced,interaction,freeState]
  rcases le_total t s with w|w
  · exact g α u (((le_max_left ..).trans v).trans
      (le_add_of_nonneg_right (u 2))) r t ⟨e,w⟩
  have q (i : Fin 6) (o : i ≠ 5) : max B A ≤ α i := (le_max_right ..).trans (k i o)
  obtain ⟨z,k⟩ := a α ((le_max_left ..).trans (q 0 (by norm_num)))
    ((le_max_left ..).trans (q 2 (by norm_num))) t w
  have y : ‖actual r t - freeState d t‖ ≤ s*(η/2) :=
    l α u (fun i h => (le_max_right ..).trans (q i h)) r t i
  rw [composite,← sub_sub,scaleTime,z,mul_one]
  refine (norm_sub_le ..).trans ((add_le_add (y.trans
    (mul_le_mul_of_nonneg_right w (half_pos p).le)) ?_).trans_eq
    (show t*(η/2)+t*(η/2)=η*t by ring))
  rw [norm_smul,Real.norm_of_nonneg e.le]
  exact mul_le_mul_of_nonneg_left k e.le

theorem charged_measured (h : Chamber d L hi) (f : Charged.Controlled d L hi) (p : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K),
      ∀ t ∈ Icc (0:ℝ) 10, Estimate r t η := by
  let E := scale (electricUnit ε) readE
  let B := scale (magneticUnit ε) readB
  let C := 1 + Real.sqrt E + Real.sqrt B
  have c : 1 ≤ C := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have i := zero_lt_one.trans_le c
  obtain ⟨H,x,g⟩ := charged_matched h f (div_pos p i)
  refine ⟨H,x,?_⟩
  intro α m j K r t u
  let Y := actual r t - composite d α t
  have z : C * ‖Y‖ ≤ η * scaleTime α t := by
    rw [← le_div_iff₀' i,mul_div_right_comm]
    exact g α m j r t u
  have l : ‖Y‖ ≤ η * scaleTime α t :=
    (le_mul_of_one_le_left (norm_nonneg _) c).trans z
  have a (x : ℝ) (q : 0 ≤ x) (j : Real.sqrt x ≤ C) :
      x * ‖Y‖^2 ≤ (η * scaleTime α t)^2 := by
    rw [← Real.sq_sqrt q,← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right j (norm_nonneg _)).trans z) 2
  obtain ⟨⟨s,k⟩,⟨y,w⟩⟩ := reading r m u
  refine ⟨l,s,y,k.trans (a _ (scale_nonneg ..) ?_),w.trans (a _ (scale_nonneg ..) ?_)⟩
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (Real.sqrt_nonneg B))
  exact le_add_of_nonneg_left (by positivity)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
