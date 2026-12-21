/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistRegular
public import PlasmaLean.Design.CircularPersistInvariant

/-! # Analytic conjugacy of the physical section return to the prescribed rotation -/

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

def Rotates (Z : ℝ → Plane) (W : Space → Space) (x : ℝ) :=
  ∃ Y : ℝ → Plane, AnalyticOnNhd ℝ Y univ ∧ (∀ s, deriv Y s ≠ 0) ∧
    Function.Periodic Y (2*π) ∧ (∀ s u, Y s = Y u → ∃ n : ℤ, u = s + n • (2*π)) ∧
    range Y = range Z ∧ ∀ s, back W (2*π) (Y s) = Y (s+2*π*x)

theorem return_label (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) B t x r b) (pr : 0 < r)
    (vac : VacuumField V W) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, W (torusMap R z q) = a.X q)
    (ag : AnalyticOnNhd ℝ g univ) (right : ∀ q : Plane, a.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (a.A q,q.2) = q.1) (s : ℝ) :
    back W (2*π) (sectionOf R z g s) = sectionOf R z g (s+2*π*x) := by
  have pu := (label_periods a right left).2
  obtain ⟨seed⟩ := h.immersed ak
  have path := winding_path h ak a pr ag right vac cov val s
  unfold sectionOf
  rw [path.back_eq two_pi_pos.le]
  unfold relabel
  have shift (y : ℝ) : g (y,2*π) = g (y,0) := by simpa using pu y 0
  rw [shift]
  let m := g (s+2*π*x,0)
  have e := seed.ku m 0
  rw [zero_add] at e
  apply Prod.ext
  · simpa [torusMap,cylPoint,slice,m] using congrArg (fun v : Space => v 0) e
  · exact congrArg (fun v : Space => v 2) e

theorem rotates (d : SectionWitness F R z ι) (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) B t x r b) (pr : 0 < r)
    (vac : VacuumField V W) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, W (torusMap R z q) = a.X q) : Rotates d.Z W x := by
  obtain ⟨g,ag,right,left⟩ := labels a
  obtain ⟨px,_⟩ := label_periods a right left
  obtain ⟨seed⟩ := h.immersed ak
  have reg := section_regular h ak a ag right
  refine ⟨sectionOf R z g,fun s _ => (reg s).1,fun s => (reg s).2,?_,?_,?_,?_⟩
  · intro s
    have eq := seed.kx (g (s,0)) 0
    unfold sectionOf
    rw [px]
    apply Prod.ext
    · simpa [torusMap,cylPoint,slice] using congrArg (fun v : Space => v 0) eq
    · exact congrArg (fun v : Space => v 2) eq
  · intro s u e
    apply labels_injective h a right
    rw [← point_slice,← point_slice R z (g (u,0),0)]
    exact congrArg (fun v => point (0,v)) e
  · rw [← slice_range d inside]
    apply Subset.antisymm
    · rintro _ ⟨s,rfl⟩
      exact ⟨g (s,0),rfl⟩
    · rintro _ ⟨s,rfl⟩
      exact ⟨a.A (s,0),by unfold sectionOf; rw [left (s,0)]⟩
  · intro s
    exact return_label h ak a pr vac cov val ag right left s

end Persist

end PlasmaLean.Circular.Construction.Flow
