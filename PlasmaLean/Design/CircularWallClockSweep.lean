/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockTravel
public import PlasmaLean.Design.CircularSweepAnalytic

/-! # Analytic suspension of a return curve on a vacuum section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist





open Filter Topology

variable {V : Set Space} {B : Space → Space} {Z : ℝ → Plane} {β : ℝ}

theorem clock_sweep (vac : VacuumField V B) (a : AnalyticOnNhd ℝ Z univ)
    (tr : ∀ x, Travels V B (2*π) (Z x))
    (rot : ∀ x, back B (2*π) (Z x) = Z (x+2*π*β)) :
    Sweep (track B) Z β B := by
  refine ⟨a,?_,?_,fun x t ht => (track_solution vac (tr x) t (Ioo_subset_Icc_self ht)).1⟩
  · exact fun x => track_seam vac (tr x) (tr (x+2*π*β)) (rot x)
  · intro x t ht
    apply sweep_joint vac _ (abs_lt.mpr ht)
    filter_upwards [travels_near two_pi_pos.le vac (tr x)] with y hy
    exact ⟨(track_path vac hy).1,track_solution vac hy⟩

theorem clock_sweep_embedded (vac : VacuumField V B) (a : AnalyticOnNhd ℝ Z univ)
    (tr : ∀ x, Travels V B (2*π) (Z x))
    (rot : ∀ x, back B (2*π) (Z x) = Z (x+2*π*β))
    (per : Function.Periodic Z (2*π)) (pos : ∀ x, 0 < 1+(Z x).1)
    (irr : Irrational β) (inj : ∀ x y, Z x = Z y → ∃ n : ℤ, x = y+n • (2*π))
    (k : ℤ) :
    let U := suspend (track B) Z β
    let R := fun x t : ℝ => 1+(U (k*t-x) t).1
    let z := fun x t : ℝ => (U (k*t-x) t).2
    Irrational ((k:ℝ)-β) ∧ (∀ L : ℝ, 0 < L → FieldTorus (L • B) R z (k-β)) ∧
    InjectiveModPeriods R z ∧ Topology.IsClosedEmbedding (torusEmb R z) ∧ EmbeddedTorus R z ∧
    AnalyticOnNhd ℝ (torusMap R z) univ ∧ range (torusMap R z) ⊆ V := by
  intro U R z
  have sw := clock_sweep vac a tr rot
  have px (x t : ℝ) : U (x+2*π) t = U x t := by
    unfold U suspend
    rw [add_sub_right_comm,per]
  have ip (x y t : ℝ) (e : U x t = U y t) : ∃ n : ℤ, x = y+n • (2*π) := by
    have lab := track_injective vac (tr (x-turnAngle t*β)) (tr (y-turnAngle t*β))
      (Ioo_subset_Icc_self (turn_open t)) e
    obtain ⟨n,hn⟩ := inj _ _ lab
    exact ⟨n,by linarith⟩
  obtain ⟨pr,inside,ang⟩ := sweep_properties (α := β) vac tr pos
  obtain ⟨ir,tor,it,cl,emb⟩ := sweep_relabel (Y := U) vac inside irr k sw.analytic.contDiff
    px (suspend_period _ _ _) pr ang ip sw.deriv
  refine ⟨ir,tor,it,cl,emb,sw.analytic_torus k,?_⟩
  rintro _ ⟨⟨x,t⟩,rfl⟩
  change cylPoint (1+(U (k*t-x) t).1) t (U (k*t-x) t).2 ∈ V
  rw [cyl_position]
  exact inside _ _

end Persist

end PlasmaLean.Circular.Construction.Flow
