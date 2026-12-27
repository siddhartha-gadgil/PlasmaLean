/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphForwardJoin
public import PlasmaLean.Design.CircularMovingGraphLayerBound

/-! # Geometric bound on losses and gains between kicks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville


variable {G : Vec3 → Vec3} {k : ℝ} {φ : ℝ → Phase → Phase} {U : Set Space}


open scoped ENNReal



theorem trajectory_distance (f : ReversibleFlow k G φ) (z : Phase) (s t : ℝ) :
    dist (loc (φ s z)) (loc (φ t z)) ≤ |s-t| * ‖vel z‖ := by
  let e : Vec3 ≃L[ℝ] Space := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have dx (r : ℝ) : HasDerivAt (fun a => loc (φ a z)) (vel (φ r z)) r :=
    e.hasFDerivAt.comp_hasDerivAt r (projected (x := fun a => φ a z) (f.ode z r)).1
  have l := lipschitzWith_of_nnNorm_deriv_le (f := fun a => loc (φ a z)) (C := ‖vel z‖₊)
    (fun a => (dx a).differentiableAt) (fun a => by
      rw [(dx a).deriv]
      exact_mod_cast (vel_flow f a z).le)
  simpa [Real.dist_eq,mul_comm] using l.dist_le_mul s t

def live (φ : ℝ → Phase → Phase) (U D : Set Space) (s : ℝ) : Set Phase :=
  survival φ U s ∩ (loc ∘ φ s) ⁻¹' D

theorem crossed {D : Set Space} (du : D ⊆ U) {z : Phase} {s t : ℝ}
    (a : z ∈ live φ U D s) (b : z ∉ live φ U D t) :
    ∃ r : ℝ, |s-r| ≤ |s-t| ∧ loc (φ r z) ∈ Dᶜ := by
  by_cases e : loc (φ t z) ∈ D
  · have bad : ¬ ∀ r ∈ Icc 0 t, loc (φ r z) ∈ U := fun m => b ⟨m,e⟩
    push Not at bad
    obtain ⟨r,hr,out⟩ := bad
    have lt : s < r := lt_of_not_ge fun ge => out (a.1 r ⟨hr.1,ge⟩)
    refine ⟨r,?_,fun i => out (du i)⟩
    rw [abs_of_neg (sub_neg.mpr lt),abs_of_neg (sub_neg.mpr (lt.trans_le hr.2))]
    linarith [hr.2]
  exact ⟨t,le_rfl,e⟩

theorem live_bound (f : ReversibleFlow k G φ) {D : Set Space} (du : D ⊆ U)
    (z : Phase) (s t : ℝ) (a : z ∈ live φ U D s) (b : z ∉ live φ U D t) :
    φ s z ∈ layer D |s-t| := by
  obtain ⟨r,hr,out⟩ := crossed du a b
  refine ⟨a.2,?_⟩
  rw [vel_flow f]
  exact (infDist_le_dist_of_mem out).trans ((trajectory_distance f z s r).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))

theorem live_formula (f : ReversibleFlow k G φ) (op : IsOpen U)
    (h : ℝ) (n : ℕ) (t β : ℝ) (en : Bool) {D : Set Space} (md : MeasurableSet D) :
    forwardMass φ U h n t β en D =
    ∫⁻ z, (live φ U D t).indicator
      ((fairFlip ∘ backwardLeg φ U h)^[n] 1) z ∂ensemble (Liouville.weight β en) := by
  have e := f.dual_iterate (measurable_weight β en) op h n
    (f.measurable_killedLeg op t (measurable_one.indicator (loc_cont.measurable md)))
    (show Measurable (1 : Phase → ℝ≥0∞) from measurable_const)
  simp only [Pi.one_apply,mul_one] at e
  unfold forwardMass
  rw [← e]
  apply lintegral_congr
  intro z
  simp [live,indicator,killedLeg]
  split_ifs <;> simp_all

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
