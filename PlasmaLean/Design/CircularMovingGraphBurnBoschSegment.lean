/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschCheck

/-! # Concatenating adjacent panel certificates -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set


/-- Four integer totals in the order mean lower, mean upper, second moment
upper and fuel cost upper. Their denominators are fixed by the grid. -/
structure Totals where
  low : ℕ
  high : ℕ
  sq : ℕ
  fuel : ℕ

def packet (i : ℕ) (p : Box) : Totals :=
  ⟨p.w*p.l, p.z*p.u, p.z*p.u^2, p.z*p.u*(25*(i+1)+9006)⟩

def combine (p q : Totals) : Totals :=
  ⟨p.low+q.low, p.high+q.high, p.sq+q.sq, p.fuel+q.fuel⟩

/-- A tiling with an integer sum for each additive statistic. -/
def Segment (i j : ℕ) (t : Totals) : Prop :=
  i ≤ j ∧ ∃ b : ℕ → Box, (∀ r ∈ Finset.Ico i j, check r (b r) = true) ∧
    ∀ f : Totals → ℕ, (∀ x y, f (combine x y) = f x + f y) →
      ∑ r ∈ Finset.Ico i j, f (packet r (b r)) = f t

theorem Segment.single (i : ℕ) (p : Box) (t : Totals)
    (ok : check i p = true) (eq : packet i p = t) : Segment i (i+1) t := by
  refine ⟨Nat.le_succ i, fun _ => p, ?_, ?_⟩
  · intro r hr
    have := Finset.mem_Ico.mp hr
    obtain rfl : r = i := by omega
    exact ok
  · intro f _
    rw [← eq, Finset.sum_Ico_eq_sum_range]
    simp

theorem Segment.join (i j k : ℕ) (x y t : Totals)
    (a : Segment i j x) (b : Segment j k y) (eq : combine x y = t) :
    Segment i k t := by
  obtain ⟨ij,p,hp,sp⟩ := a
  obtain ⟨jk,q,hq,sq⟩ := b
  let z := fun r => if r < j then p r else q r
  refine ⟨ij.trans jk, z, ?_, ?_⟩
  · intro r hr
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp hr
    unfold z
    split
    · rename_i e
      exact hp r (Finset.mem_Ico.mpr ⟨l,e⟩)
    · rename_i e
      exact hq r (Finset.mem_Ico.mpr ⟨le_of_not_gt e,u⟩)
  · intro f hf
    rw [← eq, hf, ← sp f hf, ← sq f hf,
      ← Finset.sum_Ico_consecutive (fun r => f (packet r (z r))) ij jk]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro r hr
      exact congrArg (fun v => f (packet r v)) (ite_eq_left (Finset.mem_Ico.mp hr).2)
    · refine Finset.sum_congr rfl ?_
      intro r hr
      exact congrArg (fun v => f (packet r v)) (ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hr).1))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
