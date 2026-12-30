/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularGradient

/-! # Space and momentum derivatives of the limiting angular profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ}

variable {a : Preparation} {c q R C K : ℝ} {Ω : Set Space}
  {x : Zone a c 1} {D : Data}
  (l : SpatialLaunch x q R C K Ω D)

local notation "Phase₀" => Flight.Species.Phase
local notation "m₀" => Flight.Species.ν

variable {α : Fin 6 → ℝ} (p : ∀ i, 0 ≤ α i) {s : ℝ}


/-- Restriction to one species. -/
def slot (F : Phase₀ → ℝ) (i : Fin 6) (y : Space × Space) := F (y.1,i,y.2)

def derivative (F : Phase₀ → ℝ) (z : Phase₀) :=
  fderiv ℝ (slot F z.2.1) (z.1,z.2.2)

theorem cubic_measurable (α : Fin 6 → ℝ) (i : Fin 6) :
    Measurable (fun r : ℝ => α i / r^3) := by fun_prop

include p in
theorem cubic_nonneg (i : Fin 6) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ α i / r^3 := div_nonneg (p i) (pow_nonneg hr _)

include p in
theorem slot_eq (x : Zone a c 1) (q : ℝ) (D : Data)
    (hs : 0 < s) (i : Fin 6) (y : Space × Space) :
    slot (angular x q D (fun i r => α i / r^3) s) i y =
    ∑ k, damp (level k*α i) s y.2 * piece x q D k i y.1 y.2 := by
  unfold slot angular limitTrace evolve
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [← mul_div_assoc]
  by_cases h : y.2 = 0
  · by_cases a : k = .scalar
    · simp [a,level,damp_zero,piece]
    · simp [piece,h,part_at_zero _ a]
  rw [damp_eq (mul_nonneg (level_nonneg _) (p i)) hs h]
  rfl

include l p

theorem angular_joint (hs : 0 < s) (i : Fin 6) (y : Space × Space) :
    ContDiffAt ℝ 1 (fun z : ℝ × Space × Space =>
      slot (angular x q D (fun i r => α i / r^3) z.1) i z.2) (s,y) := by
  have e : (fun z : ℝ × Space × Space =>
      slot (angular x q D (fun i r => α i / r^3) z.1) i z.2) =ᶠ[𝓝 (s,y)]
      (fun z => ∑ k, damp (level k*α i) z.1 z.2.2 * piece x q D k i z.2.1 z.2.2) := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact slot_eq p x q D hz i z.2
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  apply ContDiffAt.sum
  intro k _
  have g := (damp_joint (level k*α i) hs y.2).comp (s,y)
    (show ContDiffAt ℝ 1 (fun z : ℝ × Space × Space => (z.1,z.2.2)) (s,y) by fun_prop)
  exact g.mul (((piece_smooth l k i).of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
    contDiff_snd).contDiffAt

theorem angular_slot (hs : 0 < s) (i : Fin 6) :
    ContDiff ℝ 1 (slot (angular x q D (fun i r => α i / r^3) s) i) := by
  rw [contDiff_iff_contDiffAt]
  exact fun y => (angular_joint l p hs i y).comp y (contDiffAt_const.prodMk contDiffAt_id)

theorem derivative_eq (hs : 0 < s) (z : Phase₀) :
    derivative (angular x q D (fun i r => α i / r^3) s) z =
    ∑ k, (damp (level k*α z.2.1) s z.2.2 •
      fderiv ℝ (fun y : Space × Space => piece x q D k z.2.1 y.1 y.2) (z.1,z.2.2) +
      piece x q D k z.2.1 z.1 z.2.2 • fderiv ℝ
        (fun y : Space × Space => damp (level k*α z.2.1) s y.2) (z.1,z.2.2)) := by
  have d (k : Mode) := ((damp_smooth (level k*α z.2.1) s).comp
    (contDiff_snd (E:=Space))).differentiable (by simp) (z.1,z.2.2)
  have c (k : Mode) := (piece_smooth l k z.2.1).differentiable (by simp) (z.1,z.2.2)
  rw [derivative,funext (slot_eq p x q D hs z.2.1) ]
  exact (fderiv_fun_sum (u:=Finset.univ) (fun k _ => (d k).mul (c k))).trans <|
    Finset.sum_congr rfl fun k _ => fderiv_fun_mul (d k) (c k)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
