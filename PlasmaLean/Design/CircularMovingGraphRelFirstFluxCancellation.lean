/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxFrame

/-! # A transport estimate from static weak balance laws alone -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {g : Space → ℝ} {v : Space} {r s t : ℝ}

namespace Frame

variable (f : Frame W T H g v)
include f

theorem transport (p : Balance W H M ρ S J) {L : ℝ → ℝ}
    (i : IntervalIntegrable L volume 0 T)
    (e : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc s T,
      |testMass (shift g T v s) S u + testFlux (shift g T v s) J u -
        L u - testMass (tangent g T v s) ρ u| ≤ K) :
    |testMass (shift g T v T) ρ T - (∫ u in (0:ℝ)..T, L u) -
      testMass (shift g T v 0) ρ 0| ≤ K*T := by
  let G := fun r => testMass (shift g T v r) ρ r - ∫ u in (0:ℝ)..r, L u
  have a := f.ready.1
  have z : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,a⟩
  suffices q : |G T - G 0| ≤ K*T by simpa only [G,intervalIntegral.integral_same,sub_zero] using q
  apply uniform_cancel a (f.cont p)
  intro s hs t ht
  have b : t ∈ Icc 0 T := ⟨hs.1.trans ht.1,ht.2⟩
  have k : uIcc s t ⊆ uIcc 0 T := by
    rw [uIcc_of_le a]
    exact uIcc_subset_Icc hs b
  have l : IntervalIntegrable L volume 0 s := i.mono_set (by
    rw [uIcc_of_le a]; exact uIcc_subset_Icc z hs)
  have j := i.mono_set k
  have h : uIcc s t ⊆ uIcc 0 H := by
    rw [uIcc_of_le p.duration]
    exact (uIcc_subset_Icc hs b).trans (Icc_subset_Icc_right f.ready.2)
  have d := f.inside s hs
  have c := shift_smooth (T:=T) (v:=v) (r:=s) f.smooth
  have m : HasCompactSupport (shift g T v s) := f.compact.of_isClosed_subset (isClosed_tsupport _) d
  obtain ⟨x,w⟩ := p.weak _ c m (d.trans f.sub)
  have y := (source_test p c.continuous m (d.trans f.sub)).mono_set h
  have u := w s (Icc_subset_Icc_right f.ready.2 hs) t (Icc_subset_Icc_right f.ready.2 b)
  have o := f.change p hs b
  obtain ⟨l₀,r₀⟩ := f.interval p hs b
  have n : |∫ r in s..t, testMass (shift g T v s) S r + testFlux (shift g T v s) J r -
      L r - testMass (tangent g T v s) ρ r| ≤ K*(t-s) := by
    rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr ht.1)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    have rr := uIoc_subset_uIcc hr
    rw [uIcc_of_le ht.1] at rr
    rw [Real.norm_eq_abs]
    exact e s hs r ⟨rr.1,rr.2.trans ht.2⟩
  rw [intervalIntegral.integral_sub (((y.add (x.mono_set h)).sub j)) l₀,
    intervalIntegral.integral_sub (y.add (x.mono_set h)) j,
    intervalIntegral.integral_add y (x.mono_set h)] at n
  dsimp only [G,correction]
  rw [intervalIntegral.integral_sub l₀ r₀]
  apply le_trans _ n
  exact le_of_eq (congrArg abs (by linarith only [o,u,intervalIntegral.integral_add_adjacent_intervals l j]))

end Frame

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
