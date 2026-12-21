/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistAnnulus

/-! # Invariance of the lifted periodic graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem graph_invariant (d : SectionWitness F R z ι) {f : ℝ → ℝ} {r σ c : ℝ}
    {P : Plane → Plane} (pr : 0 < r) (pf : Function.Periodic f (2*π))
    (e : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (ins : band f r ⊆ strip d) (tw : ∀ q ∈ band f r, Twists d P σ c q)
    (inv : MapsTo P (range d.Z) (range d.Z)) :
    ∀ x : ℝ, (lifted d P (x,f x)).2 = f (lifted d P (x,f x)).1 := by
  have m (x : ℝ) : (x,f x) ∈ band f r := by simpa [band] using pr
  rw [← e] at inv
  intro x
  obtain ⟨y,hy⟩ := inv (mem_range_self x)
  obtain ⟨mem,eq,_⟩ := (tw _ (m x)).2.1
  obtain ⟨k,deck⟩ := chart_deck d mem (ins (m y)) (eq.trans hy.symm)
  rw [deck]
  simpa using (pf.zsmul k y).symm

end PlasmaLean.Circular.Construction.Flow.Persist
