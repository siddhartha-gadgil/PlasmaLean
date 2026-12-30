/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationResponse

/-! # Initial current carried by the two odd parts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

theorem radial_sum (Z : Zone a c 1) (q : ℝ) (Y : Data) (z : Space)
    (p : Species.Momentum) :
    radial Z q Y 0 (fun _ => 1) (z,p) + radial Z q Y 2 (fun _ => 1) (z,p) =
      piece Z q Y .dipole p.1 z p.2 := by
  rcases p with ⟨i,p⟩
  by_cases e : i = 0
  · subst i
    simp [radial,unitRate]
  by_cases h : i = 2
  · subst i
    simp [radial,unitRate]
  simp [radial,dipole_rest Z q Y z p e h]

theorem cutoff_odd (q R : ℝ) (i : Fin 6) (p : Space) :
    cutoffWeight q R (i,-p) = -cutoffWeight q R (i,p) := by
  simp only [cutoffWeight,indicator,CapLocal.slab,mem_prod,mem_univ,mem_closedBall_zero_iff,
    norm_neg,weight_odd]
  split <;> simp

theorem zero_even {f : Species.Phase → ℝ} (q R : ℝ)
    (m : MemLp f 2 Species.ν)
    (p : ∀ z i y, f (z,i,-y) = f (z,i,y)) :
    toCurrent q R f = 0 := by
  apply Lp.ext
  filter_upwards [toCurrent_eq q R m,sections m,
    Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with z a b c
  rw [a,c,Pi.zero_apply,currentPart,integral_prod _ (section_bound q R b).1,integral_count]
  apply Finset.sum_eq_zero
  intro i _
  let g (y : Space) := f (z,i,y) • cutoffWeight q R (i,y)
  have e : (fun y => g (-y)) = fun y => -g y := by
    funext y
    simp only [g,p,cutoff_odd,smul_neg]
  have h := congrArg (fun k => ∫ y : Space, k y) e
  change (∫ y, g (-y)) = ∫ y, -g y at h
  rw [integral_neg_eq_self,integral_neg] at h
  apply (smul_eq_zero.mp (show (2:ℝ) • (∫ y, g y) = 0 by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact h)).resolve_left (by norm_num)

include l

theorem share_sum :
    share l 0 + share l 2 = toCurrent q R (launch Z q Y) := by
  let f := launch Z q Y
  let g := fun i => radial Z q Y i (fun _ => 1)
  have a := (launch_test l).mem
  have b := full_mem l 0
  have c := full_mem l 2
  have z : toCurrent q R ((f - g 0) - g 2) = 0 := by
    apply zero_even q R ((a.sub b).sub c)
    intro z i y
    simp only [Pi.sub_apply,sub_sub,radial_sum Z q Y z (i,-y),radial_sum Z q Y z (i,y)]
    simp only [piece,Angular.part,Angular.odd,neg_neg]
    ring
  rw [subtract q R a b,subtract q R (a.sub b) c,z,add_zero]
  rfl

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
