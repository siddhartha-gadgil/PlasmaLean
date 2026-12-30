/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureRateCut

/-! # Arbitrary cuts and observation windows with an error linear in elapsed time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}

open Rel.Transfer PhaseData

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)
variable {t : ℝ}


theorem count_integrable (tr : Trace d.profile d.evolution U)
    (ht : t ∈ Icc 0 10) (D : Set Space) :
    IntervalIntegrable (Stability.count v.a.p b₀.P U D) volume 0 t := by
  let A := closedBall (0:Space) (Λ*b₀.R+10)
  have m : MeasurableSet A := measurableSet_closedBall
  have f : volume (D ∩ A) ≠ ⊤ := ne_top_of_le_ne_top measure_closedBall_lt_top.ne
    (measure_mono inter_subset_right)
  have j : Stability.count v.a.p b₀.P U D = Stability.count v.a.p b₀.P U (D ∩ A) := by
    funext s
    let G (z : Space) := Operation.events v.a.p b₀.P (U s z)
    have eq : A.indicator G = G := by
      funext z
      by_cases i : z ∈ A
      · exact indicator_of_mem i _
      rw [indicator_of_notMem i]
      exact (congrArg (Operation.events v.a.p b₀.P) (tr.spatial _ _ i) |>.trans
        (events_zero _ _)).symm
    exact ((congrArg (fun f => ∫ z in D, f z) eq.symm).trans (setIntegral_indicator m))
  rw [j]
  exact (Stability.count_int (Operation.cells_of_traces b₀.box tr) f ht).1

include g in
theorem Radials.burn (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ B) (ht : t ∈ Icc 0 10) (D : Set Space) :
    |Stability.burn v.a.p b₀.P U D t - referenceYield x y Λ D t| ≤ eventPrice b₀ hi*B*t := by
  obtain ⟨i,j⟩ := reference_integrable x y Λ D ht
  rw [Stability.burn,← j,← intervalIntegral.integral_sub (count_integrable d tr ht D) i,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=eventPrice b₀ hi*B) ?_).trans_eq ?_
  · intro s hs
    rw [uIoc_of_le ht.1] at hs
    exact g.count d tr h ⟨hs.1.le,hs.2.trans ht.2⟩ D
  rw [sub_zero,abs_of_nonneg ht.1]

include g in
theorem Radials.burn_between (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ B) (ht : t ∈ Icc 0 10) {s : ℝ} (hs : s ∈ Icc 0 t)
    (D : Set Space) :
    |(Stability.burn v.a.p b₀.P U D t - Stability.burn v.a.p b₀.P U D s) -
      (referenceYield x y Λ D t - referenceYield x y Λ D s)| ≤ eventPrice b₀ hi*B*(t-s) := by
  have hp := Icc_subset_Icc_right ht.2 hs
  obtain ⟨i,j⟩ := reference_integrable x y Λ D ht
  obtain ⟨i',j'⟩ := reference_integrable x y Λ D hp
  have c := count_integrable d tr ht D
  have c' := count_integrable d tr hp D
  have o := c'.symm.trans c
  have p := i'.symm.trans i
  rw [Stability.burn,Stability.burn,← j,← j',
    ← intervalIntegral.integral_add_adjacent_intervals c' o,
    ← intervalIntegral.integral_add_adjacent_intervals i' p,
    add_sub_cancel_left,add_sub_cancel_left,← intervalIntegral.integral_sub o p,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=eventPrice b₀ hi*B) ?_).trans_eq ?_
  · intro r hr
    rw [uIoc_of_le hs.2] at hr
    exact g.count d tr h ⟨hs.1.trans hr.1.le,hr.2.trans ht.2⟩ D
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
