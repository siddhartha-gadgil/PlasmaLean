/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankBound

/-! # Integrating over initial times bounds each side by its own capped delays -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

theorem Good.switch_integral {r u v d : ℝ} (g : Good A i z) (_o : IsOpen A)
    (_q : |σ| = 1) (p : 0 ≤ d) (j : r ∈ Icc 0 d) (h₀ : 0 ≤ u) (h₁ : v+r ≤ 10) :
    (∫ a in Ioc u v, switchSide A σ a (a+r) z) ≤ dirCost A σ d z := by
  let l := Capped.delay (allTimes A z) d
  let H (t : ℝ) := (Icc (t-r) (t+l t-r)).indicator (fun _ => (1:ℝ))
  have k : ∀ t ∈ times A σ z, Integrable (H t) := by
    intro t _
    exact (integrableOn_const (C:=(1:ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have i : Integrable (fun a => ∑ t ∈ times A σ z, H t a) := integrable_finsetSum _ k
  have n : 0 ≤ᵐ[volume] (fun a => ∑ t ∈ times A σ z, H t a) :=
    ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have m : ∀ᵐ a : ℝ, a+r ∉ hits A z := by
    have e : ((fun a => a+r) ⁻¹' hits A z).Finite :=
      g.finite.preimage (fun _ _ _ _ h => add_right_cancel h)
    apply ae_iff.mpr
    simp only [not_not]
    exact e.measure_zero volume
  refine (integral_mono_of_nonneg ?_ i.integrableOn ?_).trans ((setIntegral_le_integral i n).trans_eq ?_)
  · filter_upwards with a
    change (0:ℝ) ≤ switchSide A σ a (a+r) z
    unfold switchSide
    split <;> norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae m] with a b e
    have y : a+r ∈ I := ⟨add_nonneg (h₀.trans b.1.le) j.1,(add_le_add_left b.2 _).trans h₁⟩
    have x : a ≤ a+r := le_add_of_nonneg_right j.1
    refine (g.switch_bound σ ⟨h₀.trans b.1.le,x.trans y.2⟩ y x (fun w => e ⟨y,w⟩)
      (by simpa using j.2)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro t _
    have v : a+r ∈ Icc t (t+l t) ↔ a ∈ Icc (t-r) (t+l t-r) := by
      simp only [mem_Icc,sub_le_iff_le_add,le_sub_iff_add_le]
    simp only [H,indicator,← v,l]
  rw [integral_finsetSum _ k,dirCost]
  apply Finset.sum_congr rfl
  intro t _
  have e : 0 ≤ l t := by
    rcases Capped.mem_options.mp (Capped.delay_mem (F:=allTimes A z) (d:=d) (t:=t)) with
      a|⟨u,_,w,a⟩
    · exact p.trans_eq a.symm
    exact (sub_nonneg.mpr w.le).trans_eq a
  unfold H
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    sub_sub_sub_cancel_right,add_sub_cancel_left,max_eq_left e,smul_eq_mul,mul_one]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
