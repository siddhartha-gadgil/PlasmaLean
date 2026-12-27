/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelCheck

/-! # Combining disjoint certificates of the widened comparison grid -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Bosch (Box Totals combine)

/-- The first four totals control the two means, the second moment and the
incident cost. For cost the common denominator is 800, since 3·15.01/2 is
18012/800. The last two totals split at 48.5 keV, the node with index 1552. -/
def packet (i : ℕ) (p : Box) : Totals :=
  ⟨p.w*p.l,p.z*p.u,p.z*p.u^2,p.z*p.u*(25*(i+1)+18012),
    p.z*p.u*(i+1-1552),p.w*p.l*(1552-(i+1))⟩

/-- A tiling with an integer sum for each additive statistic. -/
def Segment (i j : ℕ) (t : Totals) : Prop :=
  i ≤ j ∧ ∃ b : ℕ → Box, (∀ r ∈ Finset.Ico i j, check r (b r) = true) ∧
    ∀ f : Totals → ℕ, (∀ x y, f (combine x y) = f x + f y) →
      ∑ r ∈ Finset.Ico i j, f (packet r (b r)) = f t

/-- A single panel with two exact integer identities. -/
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

/-- Join adjacent checked intervals without changing the individual witnesses. -/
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

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
