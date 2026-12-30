/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressJump

/-! # Precise Fourier labels and independent pressure tests on each sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

/-- The height sequence is the physical normal variation read in the reference
coordinates, including the angular area and speed factors. -/
def Reads (i : CurvedFace) (h : Label) (a : Heights) : Prop :=
  ∀ j, a j = WallLinear.coefficients i h j

theorem Reads.unique {h : Label} {a b : Heights} (p : Reads i h a) (q : Reads i h b) : a = b :=
  lp.ext (funext fun j => (p j).trans (q j).symm)

theorem reads_zero (i : CurvedFace) : Reads i 0 0 := by
  intro j
  simp [coefficients,loadCoeff,faceMean]

theorem reads (r : Normal u s) (a : Motion i o Ψ) :
    Reads i (first a) (r.h (s.i a)) ∧ Reads o (last a) (r.g (s.i a)) := by
  rw [r.first_eq,r.last_eq]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- Any one spatial test supplies simultaneous, matched heights. -/
def joined (i o : CurvedFace) (Ψ : Space ≃ₜ Space)
    {Y : Space → Space} (c : ContDiff ℝ 1 Y) : Motion i o Ψ :=
  ⟨(Audit.component Ψ i Y,Audit.component Ψ o Y,Y,Y),
    show PlasmaMotion i o Ψ _ _ Y Y from ⟨c,c,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩

include u in
/-- The component on the inner sheet can be prescribed while holding the outer
sheet fixed. Disjointness suffices, with no distance constants. -/
theorem isolate {Y : Space → Space} (c : ContDiff ℝ 1 Y) :
    ∃ Z : Space → Space, ContDiff ℝ 1 Z ∧
      Audit.component Ψ i Z = Audit.component Ψ i Y ∧ Audit.component Ψ o Z = 0 := by
  have h := disjoint_left.mp (face_separation u).2.2
  have sub : range (movedPoint Ψ i) ⊆ (range (movedPoint Ψ o))ᶜ := fun _ hp => h hp
  obtain ⟨χ,m,_,g,a⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (point_compact Ψ o).isClosed.isOpen_compl (point_compact Ψ i).isClosed sub
  refine ⟨fun t => χ t • Y t,m.smul c,?_,?_⟩
  · funext t
    simp [Audit.component,(a _).mp (mem_range_self t)]
  funext t
  have z : χ (movedPoint Ψ o t) = 0 := by
    by_contra n
    have b : movedPoint Ψ o t ∈ Function.support χ := n
    rw [g] at b
    exact b (mem_range_self t)
  simp [Audit.component,z]

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
