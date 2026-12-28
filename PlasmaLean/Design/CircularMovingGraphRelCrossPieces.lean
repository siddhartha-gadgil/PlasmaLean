/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossSlope

/-! # Refine a step into equal pieces and a remainder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


namespace Aperture


variable {f : ℝ → ℝ} {s u e K : ℝ}

/-- The error in subadditivity is proportional to the length of
the new piece. Initial and final positions may straddle the cut. -/
def Refines (f : ℝ → ℝ) (s e : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ s → f (a+b) ≤ f a + f b + e*b

theorem Refines.iterate (h : Refines f s e) (pu : 0 < u)
    {r : ℝ} (pr : 0 ≤ r) (n : ℕ) (l : r + n*u ≤ s) :
    f (r+n*u) ≤ f r + n * (f u + e*u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at l ⊢
    have j := ih (by linarith only [l,pu])
    have k := h _ _ (by positivity : 0 ≤ r+n*u) pu.le l
    linarith only [j,k]

theorem Refines.bound (h : Refines f s e)
    (ps : 0 < s) (pu : 0 < u) (us : u ≤ s) (pe : 0 ≤ e) (pk : 0 ≤ K)
    (m : ∀ r ∈ Icc 0 s, f r ∈ Icc 0 (K*r)) :
    f s / s ≤ f u / u + e + K*u/s := by
  let n := ⌊s/u⌋₊
  have c : (n:ℝ)*u ≤ s := (le_div_iff₀ pu).mp (Nat.floor_le (by positivity))
  have d : s < ((n:ℝ)+1)*u := (div_lt_iff₀ pu).mp (Nat.lt_floor_add_one _)
  have p := sub_nonneg.mpr c
  have a := h.iterate pu p n (by linarith)
  rw [sub_add_cancel] at a
  have b := (m _ ⟨p,sub_le_self _ (by positivity)⟩).2.trans
    (mul_le_mul_of_nonneg_left (show s-n*u ≤ u by linarith only [d]) pk)
  have z := (m u ⟨pu.le,us⟩).1
  have j := mul_le_mul_of_nonneg_right c (show 0 ≤ f u + e*u by positivity)
  have l := mul_le_mul_of_nonneg_right (a.trans (add_le_add_left b _)) pu.le
  field_simp
  linarith only [l,j]

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
