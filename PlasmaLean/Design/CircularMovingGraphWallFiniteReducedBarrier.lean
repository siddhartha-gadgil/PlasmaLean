/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedTail

/-! # One-cutoff stability at order four -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Reduced

open Material WallVacuum FiniteLift

open Evolution

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}


variable {f g : Label} {B ε δ L r : ℝ}

/-- An energy barrier for a single configuration on the boundary of
the fourth-moment ball. Only one tail at this configuration is used. -/
theorem Slope.barrier (e : Slope v H W μ p q i o Ψ δ B)
    (pe : ε ∈ Ioc (0:ℝ) δ) (pL : 0 < L) (pr : 0 < r)
    (sol : Solution v H W μ p q ρ σ γ m I) (ki : IsCompact I) (c : Convex ℝ I)
    (d : UniqueDiffOn ℝ I) (z : 0 ∈ I) (ht : t ∈ I)
    (cf : FiniteLift.Regular f) (cg : FiniteLift.Regular g)
    (hit : distance f g = ε) (w : Graphs i o Ψ W f g (m.gap t))
    (small : tail L f + tail L g ≤ ε-r) :
    r^3 ≤ L^9 * B * ε * Evolution.motionEnergy v μ ρ σ m 0 := by
  have y := e sol ki c d z t ht f g cf cg (hit.le.trans pe.2) w
  rw [hit] at y
  have a : r ≤ L^3 * (size 1 f + size 1 g) := by
    unfold distance at hit
    linarith only [small,hit,split cf pL,split cg pL]
  refine (pow_le_pow_left₀ pr.le a 3).trans ?_
  rw [mul_pow,←pow_mul]
  exact (mul_le_mul_of_nonneg_left y (pow_nonneg pL.le (3*3))).trans_eq (by ring)

theorem Slope.no_exit (e : Slope v H W μ p q i o Ψ δ B)
    (pe : ε ∈ Ioc (0:ℝ) δ) (pL : 0 < L) (pr : 0 < r)
    {T : ℝ} (pt : 0 < T) (sol : Solution v H W μ p q ρ σ γ m (Icc 0 T))
    (small : L^9 * B * ε * Evolution.motionEnergy v μ ρ σ m 0 < r^3)
    (f g : ℝ → Label) (c : ContinuousOn (fun t => distance (f t) (g t)) (Icc 0 T))
    (start : distance (f 0) (g 0) < ε)
    (data : ∀ t ∈ Icc (0:ℝ) T, distance (f t) (g t) = ε →
      FiniteLift.Regular (f t) ∧ FiniteLift.Regular (g t) ∧
      Graphs i o Ψ W (f t) (g t) (m.gap t) ∧ tail L (f t) + tail L (g t) ≤ ε-r) :
    ∀ t ∈ Icc (0:ℝ) T, distance (f t) (g t) < ε := by
  intro t ht
  by_contra! hit
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right ht.2
  obtain ⟨x,hx,w⟩ := intermediate_value_Icc ht.1 (c.mono sub)
    (show ε ∈ Icc (distance (f 0) (g 0)) (distance (f t) (g t)) from ⟨start.le,hit⟩)
  change distance (f x) (g x) = ε at w
  obtain ⟨cf,cg,l,b⟩ := data x (sub hx) w
  exact small.not_ge (e.barrier pe pL pr sol isCompact_Icc (convex_Icc 0 T) (uniqueDiffOn_Icc pt)
    (left_mem_Icc.mpr pt.le) (sub hx) cf cg w l b)

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
