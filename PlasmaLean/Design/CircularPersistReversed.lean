/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistReverse

/-! # Orientation of the physical winding in the lifted graph parameter -/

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
  {B : Plane → Space} {t x r b : ℝ} {g : Plane → ℝ} {V : Set Space} {W : Space → Space}

def offset (d : SectionWitness F R z ι) (x : ℝ) := 2*π*(d.k-x)

theorem reversed_step (d : SectionWitness F R z ι) (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) B t x r b) (pr : 0 < r)
    (vac : VacuumField V W) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, W (torusMap R z q) = a.X q) (α : ℝ) :
    ∃ l : ℝ → ℝ, AnalyticOnNhd ℝ l univ ∧ (∀ u, l (u+2*π) = l u + 2*π) ∧
      (∀ u, deriv l u ∈ Icc (1/2:ℝ) 2) ∧
      ∀ u, back W (2*π) (d.Z (l u + α)) = d.Z (l (u+offset d x) + α) := by
  obtain ⟨g,ag,right,left⟩ := labels a
  let l := fun u => -g (-u,0) - α
  obtain ⟨an,deg,bd⟩ := reverse_label a ag right left α
  refine ⟨l,an,deg,bd,?_⟩
  have ht : (0:ℝ) ∈ Ioo (-(2*π)) (2*π) := ⟨neg_neg_of_pos two_pi_pos,two_pi_pos⟩
  have e (u) : d.Z (l u + α) = sectionOf R z g (-u) := by
    have init : F.u (d.Z (-g (-u,0))) 0 = d.Z (-g (-u,0)) := (interior_subset (inside _)).1
    simp [sectionOf,l,slice,d.radial,d.height,d.turn.chart _ _ ht,init]
  have per : Function.Periodic (fun u => d.Z (l u + α)) (2*π) := by
    intro u
    change d.Z (l (u+2*π) + α) = _
    rw [show l (u+2*π) = l u + 2*π from deg u,add_right_comm,d.per _]
  intro u
  rw [show u+offset d x = (u-2*π*x) + d.k • (2*π) by
    rw [offset,zsmul_eq_mul]; ring]
  refine Eq.trans ?_ (per.zsmul d.k (u-2*π*x)).symm
  rw [e,e,return_label h ak a pr vac cov val ag right left,neg_sub]
  congr 1
  ring

end Persist

end PlasmaLean.Circular.Construction.Flow
