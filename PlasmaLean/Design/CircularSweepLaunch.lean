/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepChart
public import PlasmaLean.Design.CircularSweepSeam
public import PlasmaLean.Design.CircularSweepJoint

/-! # Analytic suspension for a return curve in the magnetic chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

theorem sweep_launch (vac : VacuumField V B) (op : IsOpen S)
    (ok : ∀ q ∈ S, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (a : AnalyticOnNhd ℝ Y univ) (ins : ∀ x, Y x ∈ S)
    (rot : ∀ x, lifted d (back B (2*π)) (Y x) = Y (x+ω)) :
    Sweep (track B) (d.chart.C ∘ Y) (ω/(2*π)) B := by
  obtain ⟨_,_,_,_,chart⟩ := signed_chart d
  have mem (x) := (ok _ (ins x)).2.1
  have tr (x) := (ok _ (ins x)).1
  constructor
  · exact fun x _ => (chart _ (mem x)).1.comp (a x trivial)
  · intro x t ht
    rw [mul_div_cancel₀ _ two_pi_pos.ne']
    apply track_seam vac (tr x) (tr (x+ω)) _ t ht
    rw [← rot]
    exact (ok _ (ins x)).2.2.1.2.1.symm
  · intro x t ht
    obtain ⟨ac,nz,_⟩ := chart _ (mem x)
    obtain ⟨D,ad,l,r⟩ := inverse_chart ac nz
    apply sweep_joint vac _ (abs_lt.mpr ht)
    have m : D (d.chart.C (Y x)) ∈ S := by rw [l.self_of_nhds]; exact ins x
    filter_upwards [r,ad.continuousAt.eventually (op.eventually_mem m)] with u e h
    have tu := (ok _ h).1
    rw [e] at tu
    exact ⟨(track_path vac tu).1,track_solution vac tu⟩
  · exact fun x t ht => (track_solution vac (tr x) t (Ioo_subset_Icc_self ht)).1

end Persist

end PlasmaLean.Circular.Construction.Flow
