/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedBarrier

/-! # Stability from any diverging weight on the fourth moment -/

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


variable {B ε δ : ℝ}

def Protected (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q : ℝ) (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (ε : ℝ)
    (P : Label → Label → Prop) :=
  ∃ a > (0:ℝ), ∀ {T ρ σ γ : ℝ} {m : Paths}, 0 < T →
    Solution v H W μ p q ρ σ γ m (Icc 0 T) → Evolution.motionEnergy v μ ρ σ m 0 < a →
    ∀ f g : ℝ → Label, ContinuousOn (fun t => distance (f t) (g t)) (Icc 0 T) →
    distance (f 0) (g 0) < ε →
    (∀ t ∈ Icc (0:ℝ) T, distance (f t) (g t) = ε →
      FiniteLift.Regular (f t) ∧ FiniteLift.Regular (g t) ∧
      Graphs i o Ψ W (f t) (g t) (m.gap t) ∧ P (f t) (g t)) →
    ∀ t ∈ Icc (0:ℝ) T, distance (f t) (g t) < ε

theorem Slope.protected (e : Slope v H W μ p q i o Ψ δ B) (pb : 0 ≤ B)
    (pe : ε ∈ Ioc (0:ℝ) δ) {P : Label → Label → Prop} {L : ℝ} (pL : 0 < L)
    (hw : ∀ f g, FiniteLift.Regular f → FiniteLift.Regular g → P f g →
      tail L f + tail L g ≤ ε/2) :
    Protected v H W μ p q i o Ψ ε P := by
  obtain ⟨a,pa,limit⟩ := exists_pos_mul_lt (pow_pos (half_pos pe.1) 3) (L^9 * B * ε)
  have n : 0 ≤ L^9 * B * ε := mul_nonneg (by positivity) pe.1.le
  refine ⟨a,pa,?_⟩
  intro T ρ σ γ m pt sol l f g c start data
  apply e.no_exit pe pL (half_pos pe.1) pt sol
    ((mul_le_mul_of_nonneg_left l.le n).trans_lt limit) f g c start
  intro t ht hit
  obtain ⟨cf,cg,k,d⟩ := data t ht hit
  exact ⟨cf,cg,k,(hw _ _ cf cg d).trans_eq (by ring)⟩

def BoundedBy (w : FaceMode → ℝ) (D : ℝ) (f g : Label) :=
  Moment w D f ∧ Moment w D g

theorem cutoff {w : FaceMode → ℝ} (lim : Tendsto w cofinite atTop)
    (a : ℝ) : ∃ L > (0:ℝ), ∀ k, L < R k 0 → a ≤ w k := by
  have ev := eventually_cofinite.mp (lim.eventually (eventually_ge_atTop a))
  obtain ⟨M,h⟩ := (ev.image (fun k => R k 0)).bddAbove
  refine ⟨max 1 M,one_pos.trans_le (le_max_left ..),?_⟩
  intro k hk
  by_contra! t
  have b : R k 0 ≤ M := h (mem_image_of_mem _ (not_le.mpr t))
  exact hk.not_ge (b.trans (le_max_right ..))

include u in
theorem weighted_no_exit (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ δ > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) δ,
    ∀ w : FaceMode → ℝ, (∀ k, 0 ≤ w k) → Tendsto w cofinite atTop →
    ∀ D : ℝ, Protected v H W μ p q i o Ψ ε (BoundedBy w D) := by
  obtain ⟨δ,k,B,pb,e⟩ := slope u pm pp pq
  refine ⟨δ,k,?_⟩
  intro ε pe w n lim D
  let a := (2*|D|+1)/(ε/2)
  have p := half_pos pe.1
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨L,pL,l⟩ := cutoff lim a
  apply e.protected pb pe pL
  intro f g cf cg h
  have x := weighted n h.1 cf l
  have y := weighted n h.2 cg l
  apply le_of_mul_le_mul_left _ pa
  have z : a*(ε/2) = 2*|D|+1 := div_mul_cancel₀ _ p.ne'
  linarith only [z,x,y,le_abs_self D]

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
