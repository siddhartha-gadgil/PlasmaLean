/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConserved

/-! # Connectivity of a graph side and separation from the closed core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

theorem side_connected {f : ℝ → ℝ} {r σ : ℝ}
    (cf : Continuous f) (sg : |σ| = 1) (pr : 0 < r) :
    IsPathConnected {q : Plane | q ∈ band f r ∧ 0 < σ*(q.2-f q.1)} := by
  let G := fun q : Plane => (q.1, f q.1 + σ*q.2)
  have unit (x : ℝ) : σ*(σ*x) = x := by
    rw [← mul_assoc,← sq,← sq_abs,sg,one_pow,one_mul]
  have eq : {q : Plane | q ∈ band f r ∧ 0 < σ*(q.2-f q.1)} =
      G '' (univ ×ˢ Ioo 0 r) := by
    apply Subset.antisymm
    · rintro ⟨x,y⟩ ⟨h,p⟩
      change |y-f x| < r at h
      change 0 < σ*(y-f x) at p
      refine ⟨(x,σ*(y-f x)),⟨trivial,p,?_⟩,?_⟩
      · simpa [abs_mul,sg] using (le_abs_self (σ*(y-f x))).trans_lt (by simpa [abs_mul,sg] using h)
      · simp [G,unit]
    · rintro _ ⟨⟨x,y⟩,⟨_,l,u⟩,rfl⟩
      change 0 < y at l
      change y < r at u
      simpa [band,G,abs_mul,sg,abs_of_pos l,unit] using And.intro u l
  rw [eq]
  exact (((convex_univ : Convex ℝ (univ : Set ℝ)).isPathConnected univ_nonempty).prod
    ((convex_Ioo 0 r).isPathConnected (nonempty_Ioo.mpr pr))).image (by unfold G; fun_prop)

theorem outside_core {R z : ℝ → ℝ → ℝ} {S : Set Space} {x : Space}
    (cl : IsClosed (range (torusMap R z))) (path : IsPathConnected S)
    (dis : Disjoint S (range (torusMap R z))) (hx : x ∈ S) (out : x ∉ PhaseData.core R z) :
    Disjoint S (closure (PhaseData.core R z)) := by
  let U := (range (torusMap R z))ᶜ
  have sub : S ⊆ U := fun _ h => Set.disjoint_left.mp dis h
  apply Set.disjoint_left.mpr
  intro y hy hc
  have m : y ∈ pathComponentIn U x := (path.joinedIn x hx y hy).mono sub
  obtain ⟨u,hu,ku⟩ := mem_closure_iff.mp hc _ (cl.isOpen_compl.pathComponentIn x) m
  have a : JoinedIn U (circle 0) u := ku
  have b : JoinedIn U x u := hu
  exact out (a.trans b.symm)

end PlasmaLean.Circular.Construction.Flow.Persist
