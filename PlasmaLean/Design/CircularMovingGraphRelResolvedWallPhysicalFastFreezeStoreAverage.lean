/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeStoreLaw

/-! # Averaging the cohort conversion factor on a finite interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



variable {s T : ℝ}

theorem released_integral (p : 0 ≤ s) :
    (∫ u in (0:ℝ)..s, released s u) = s - released s 0/3 := by
  let P := fun u => u + released s u / 3
  have c : Continuous P := continuous_id.add ((released_cont s).div_const _)
  have d (u : ℝ) : HasDerivAt P (released s u) u := by
    have h := (hasDerivAt_id' u).add ((released_change s u).div_const 3)
    convert h using 1
    rw [released]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p c.continuousOn (fun u _ => d u)
    ((released_cont s).intervalIntegrable _ _)]
  simp only [P,released,retained,sub_self,mul_zero,Real.exp_zero]
  ring

theorem released_mean (p : 0 ≤ s) (q : s ≤ T) :
    (∫ u in (0:ℝ)..s, released s u) ≤ 3*T/(1+3*T) * s := by
  rw [released_integral p,div_mul_eq_mul_div,le_div_iff₀ (by have := p.trans q; positivity)]
  have e : 3*s ≤ (1+3*s)*released s 0 := by
    have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (3*s))
      (Real.exp_pos (3*(0-s))).le
    rw [← Real.exp_add,show 3*s+3*(0-s) = 0 by ring,Real.exp_zero] at a
    rw [released,retained]
    linarith only [a]
  have a := (released_bounds p).1.1
  linarith only [e,mul_le_mul_of_nonneg_right q a]

/-- The observation up to t contains at most s = max (t−δ,0)
seconds with positive excess. Earlier births are still discounted
according to how long they have had to deposit energy. -/
theorem cohort_average {δ M : ℝ} {g : ℝ → ℝ} (p : t ∈ Icc (0:ℝ) 10)
    (q : δ ∈ Icc (0:ℝ) 10) (h : 0 ≤ M) (i : IntervalIntegrable g volume 0 t)
    (k : ∀ u ∈ Icc (0:ℝ) t, g u ≤ max 0 (released (t-δ) u) * M) :
    (∫ u in (0:ℝ)..t, g u) ≤
      (3*(10-δ)/(1+3*(10-δ))*((10-δ)/10)) * M * t := by
  have m := sub_nonneg.mpr q.2
  have tail {s : ℝ} (e : s ∈ Icc 0 t) (l : t-δ ≤ s) :
      (∫ u in s..t, g u) ≤ 0 := by
    have d := i.mono_set (show Set.uIcc s t ⊆ Set.uIcc 0 t by
      rw [uIcc_of_le e.2,uIcc_of_le p.1]; exact Icc_subset_Icc e.1 le_rfl)
    refine le_trans (intervalIntegral.integral_mono_on e.2 d
      (intervalIntegrable_const (c:=(0:ℝ))) ?_) (by simp)
    intro u v₀
    refine (k u ⟨e.1.trans v₀.1,v₀.2⟩).trans ?_
    have w := Real.one_le_exp_iff.mpr
      (show 0 ≤ 3*(u-(t-δ)) by linarith only [l,v₀.1])
    rw [released,retained,max_eq_left (sub_nonpos.mpr w),zero_mul]
  rcases le_total t δ with a|a
  · have := p.1
    exact le_trans (tail ⟨le_rfl,p.1⟩ (sub_nonpos.mpr a)) (by positivity)
  have l := sub_nonneg.mpr a
  have e := sub_le_self t q.1
  have u := i.mono_set (show Set.uIcc (0:ℝ) (t-δ) ⊆ Set.uIcc 0 t by
    rw [uIcc_of_le l,uIcc_of_le p.1]; exact Icc_subset_Icc le_rfl e)
  have w := u.symm.trans i
  have j := intervalIntegral.integral_mono_on l u
    (((released_cont (t-δ)).intervalIntegrable ..).mul_const M)
    (fun x y => (k x ⟨y.1,y.2.trans e⟩).trans_eq (by rw [max_eq_right
      (released_bounds y.2).1.1]))
  rw [← intervalIntegral.integral_add_adjacent_intervals u w]
  refine le_trans (add_le_of_le_of_nonpos j (tail ⟨l,e⟩ le_rfl)) ?_
  rw [intervalIntegral.integral_mul_const]
  have b : t-δ ≤ (10-δ)/10*t := by linarith only [mul_le_mul_of_nonneg_right p.2 q.1]
  refine le_trans (mul_le_mul_of_nonneg_right (released_mean l
    (sub_le_sub p.2 (le_refl δ))) h) ?_
  have j₀ : 0 ≤ 3*(10-δ)/(1+3*(10-δ)) := by positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b j₀) h).trans_eq (by ring)

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
