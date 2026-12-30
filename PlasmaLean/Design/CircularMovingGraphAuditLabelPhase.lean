/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditLabelMotion
public import PlasmaLean.Design.CircularMovingBaseJumpStack
import all PlasmaLean.Design.CircularDenseTurns

/-! # Rigidity of the phase of an irrational straight parametrization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace ReferenceAudit

variable {i j : ClockFace} {V : Set Space}

/-- One common point propagates by the return equation. Irrationality then
identifies the entire section, including its orientation and phase. -/
theorem section_phase (pi : ∀ a u, 0 < i.R a u) (pj : ∀ a u, 0 < j.R a u)
    (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V)
    (ran : range j.toTestFace.map = range i.toTestFace.map)
    (eq : j.Y = i.Y) (ω : j.ω = i.ω) :
    ∃ s : ℝ, ∀ a, j.sectionCurve a = i.sectionCurve (a+s) := by
  have vac' : VacuumField V j.Y := by rwa [eq]
  have sub' : range j.toTestFace.map ⊆ V := by rwa [ran]
  obtain ⟨⟨s,t⟩,e⟩ := ran.subset (mem_range_self (0,0))
  obtain ⟨er,ez,n,ht⟩ := (cylPoint_eq_iff_of_pos (pi s t) (pj 0 0)).mp e
  have pr : Function.Periodic (i.R s) (2*π) := i.emb.per_φ_R s
  have pz : Function.Periodic (i.z s) (2*π) := i.emb.per_φ_z s
  have et : (0:ℝ) = t + n • (2*π) := by rw [zsmul_eq_mul,mul_comm (n:ℝ)]; exact ht
  have r₀ : i.R s 0 = j.R 0 0 := ((congrArg (i.R s) et).trans (pr.zsmul n t)).trans er
  have z₀ : i.z s 0 = j.z 0 0 := ((congrArg (i.z s) et).trans (pz.zsmul n t)).trans ez
  let d := 2*π*i.ω
  have step (m : ℕ) : j.sectionCurve (m*d) = i.sectionCurve (m*d+s) := by
    induction m with
    | zero => simp [ClockFace.sectionCurve,ClockFace.sectionPath,r₀,z₀]
    | succ m ih =>
      have a : back j.Y (2*π) (j.sectionCurve (m*d)) = j.sectionCurve (m*d+2*π*j.ω) :=
        (j.section_travel pj vac' sub' _).2
      have b : back i.Y (2*π) (i.sectionCurve (m*d+s)) = i.sectionCurve (m*d+s+d) :=
        (i.section_travel pi vac sub _).2
      rw [eq,ω,ih,b] at a
      rw [Nat.cast_succ,add_mul,one_mul,add_right_comm _ d s]
      exact a.symm
  refine ⟨s,fun a => ?_⟩
  let H := {x : ℝ | j.sectionCurve x = i.sectionCurve (x+s)}
  have ch : IsClosed H := isClosed_eq (continuousOn_univ.mp j.sectionCurve_analytic.continuousOn)
    ((continuousOn_univ.mp i.sectionCurve_analytic.continuousOn).comp (continuous_id.add continuous_const))
  suffices a ∈ closure H by rwa [ch.closure_eq] at this
  apply Metric.mem_closure_iff.mpr
  intro ε pe
  obtain ⟨_,net⟩ := turn_net i.irr pe
  obtain ⟨m,_,k,close⟩ := net a
  refine ⟨m*d - k • (2*π),?_,?_⟩
  · unfold H
    simp only [mem_ofPred_eq]
    rw [j.sectionCurve_period.sub_zsmul_eq,sub_add_eq_add_sub,i.sectionCurve_period.sub_zsmul_eq,step]
  · rw [dist_comm,Real.dist_eq,sub_right_comm]
    exact close

theorem Normalized.identify {R z A c : ℝ → ℝ → ℝ} {Z : Label}
    (n : Normalized R z) (cz : Continuous Z)
    (px : ∀ a u, Z (a+2*π,u) = Z (a,u)+2*π)
    (pu : ∀ a u, Z (a,u+2*π) = Z (a,u))
    (mp : torusMap A c = torusMap R z ∘ relabel Z) :
    Normalized A c ∧ ((∀ a u, 0 < R a u) → ∀ a u, 0 < A a u) := by
  have coord (a t : ℝ) : A a t = changeLabel R Z a t ∧ c a t = changeLabel z Z a t := by
    have e : cylPoint (A a t) t (c a t) =
        cylPoint (changeLabel R Z a t) t (changeLabel z Z a t) := congrFun mp (a,t)
    have f := square_cyl (A a t) (c a t) (changeLabel R Z a t) (changeLabel z Z a t) t
    rw [e,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at f
    constructor <;> nlinarith
  rw [show A = changeLabel R Z from funext fun a => funext fun t => (coord a t).1,
    show c = changeLabel z Z from funext fun a => funext fun t => (coord a t).2]
  exact ⟨n.pull cz px pu,fun h _ _ => h _ _⟩

/-- The wall chart of a given slope differs by a constant phase from any other
straight chart of that slope on the same surface, for the same vacuum field. -/
theorem clock_phase (pi : ∀ a u, 0 < i.R a u) (pj : ∀ a u, 0 < j.R a u)
    (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V)
    (ran : range j.toTestFace.map = range i.toTestFace.map)
    (eq : j.Y = i.Y) (ω : j.ω = i.ω) :
    ∃ s : ℝ, j.toTestFace.map = i.toTestFace.map ∘ relabel (fun q => q.1+s) := by
  obtain ⟨s,phase⟩ := section_phase pi pj vac sub ran eq ω
  have vac' : VacuumField V j.Y := by rwa [eq]
  have sub' : range j.toTestFace.map ⊆ V := by rwa [ran]
  refine ⟨s,?_⟩
  funext ⟨a,t⟩
  change j.toTestFace.map (a,t) = i.toTestFace.map (a+s,t)
  have h := j.clock_reference_eq pj vac' sub' (-a) t
  have g := i.clock_reference_eq pi vac sub (-(a+s)) t
  rw [neg_neg,ω,eq] at h
  rw [neg_neg] at g
  rw [← h,← g]
  simp only [sweptMap,Forms.torusMap,suspend,phase,Int.cast_zero,zero_mul,zero_sub,
    neg_neg,show ∀ x : ℝ, a - x + s = a + s - x from fun x => by ring]

theorem normalized_clock (n : Normalized i.R i.z) (pi : ∀ a u, 0 < i.R a u)
    (pj : ∀ a u, 0 < j.R a u) (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V)
    (ran : range j.toTestFace.map = range i.toTestFace.map)
    (eq : j.Y = i.Y) (ω : j.ω = i.ω) : Normalized j.R j.z := by
  obtain ⟨s,mp⟩ := clock_phase pi pj vac sub ran eq ω
  exact (n.identify (Z := fun q => q.1+s) (continuous_fst.add continuous_const)
    (fun a u => add_right_comm a _ _) (fun _ _ => rfl) mp).1

end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
