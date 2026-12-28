/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketLog

/-! # The compensated transport term in the compact comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

private theorem cancellation {θ β ξ ρ C A F y z S : ℝ}
    (t : 0 ≤ θ) (b : 0 ≤ β) (p : ρ ∈ Icc 0 β)
    (c : 0 ≤ C) (a : 2*C+4 ≤ A) (h : F ≤ C*(2*z))
    (u : 0 ≤ y) (v : y ≤ 2*z) (l : 0 ≤ z)
    (s : S ≤ -ξ*ρ + θ*(2*β)) :
    θ*ρ*F + y*S ≤ -ξ*ρ*y + A*θ*β*z := by
  have e := mul_le_mul_of_nonneg_left h (mul_nonneg t p.1)
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.2 t)
    (mul_nonneg c (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) l))
  have j := mul_le_mul_of_nonneg_left s u
  have w := mul_le_mul_of_nonneg_right v (mul_nonneg t (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) b))
  have q := mul_le_mul_of_nonneg_right a (mul_nonneg (mul_nonneg t b) l)
  linarith only [e,g,j,w,q]

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}
variable {t : ℝ} {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ} {x y : Space}

def principal (r : Realization T e M P D Z L d par angle H l r₀)
    (m ν : Fin 6 → Domain → ℝ) (ψ : ℝ × Space → ℝ) (i : Fin 6) (z : Domain) :=
  m i z * (ψ (Remove.location z)*Remove.action (planar r i) (diffusive (angle i)) (ν i) z +
    ν i z * fderiv ℝ ψ (Remove.location z) (1,(planar r i z).1))

def row (T : ℝ) (m ν τ : Fin 6 → Domain → ℝ) (A : ℝ)
    (θ ξ ρ : ℝ → ℝ) (χ : Cone.Tangent → ℝ) (i : Fin 6) (t : ℝ) (x y : Space) :=
  -ξ t * spatial ρ χ x * weighted T m ν i (t,x,y) +
    A * θ t * Cone.beta (lateral x) * weighted T m τ i (t,x,y)

namespace Family
variable (v : Family r α R)

def boundAction := 4 + 2 * ∑ i, v.totalAction i

theorem bound_action (i : Fin 6) : 2*v.totalAction i + 4 ≤ v.boundAction := by
  have u := Finset.single_le_sum (fun j _ => v.action_nonneg j) (Finset.mem_univ i)
  unfold boundAction
  linarith

theorem principal_bound (w : Discrepancy T L C m) (l : L < R) {n : ℕ}
    (p : 0 < h) (q : h ≤ Cone.cutoff n)
    (a : TimeTest T θ ξ) (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (i : Fin 6) (ht : t ∈ Ioc 0 T) (x : Space) (u : y ≠ 0) :
    principal r m (v.test n h) (tube θ ρ χ) i (t,x,y) ≤
      row T m (v.test n h) (v.test n 0) v.boundAction θ ξ ρ χ i t x y := by
  by_cases e : m i (t,x,y) = 0
  · simp [principal,row,weighted,phase,ht.1,ht.2,e]
  have j := w.support i (t,x,y) ht e
  have z := v.action_bound p q i (t,x,y) (Ioc_subset_Icc_self ht) j.1 u (j.2.trans l.le)
  have d := tube_stream a c k (Ioc_subset_Icc_self ht) (x := x) j.1
    (Average.V_bound (masses_pos i) y)
  have f := cancellation (a.nonneg t) (show 0 ≤ Cone.beta (lateral x) from (exp_pos _).le) (spatial_bound c k x)
    (v.action_nonneg i) (v.bound_action i) ((le_abs_self _).trans z)
    ((v.weight n p.le (q.trans (Cone.cutoff_le n))).nonneg i (t,x,y))
    (v.bound n p.le (q.trans (Cone.cutoff_le n)) i (t,x,y))
    ((v.weight n le_rfl zero_le_one).nonneg i (t,x,y)) d
  refine (mul_le_mul_of_nonneg_left f (w.bound i (t,x,y) ht).1).trans_eq ?_
  simp only [row,weighted,phase_eq m i (t,x,y) ht]
  ring

end Family

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
