/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRapid

/-! # Projecting the collision gain onto the five charged species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

namespace Charged
open MaxwellGroup Discrepancy.Comparison Discrepancy.Exterior
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {r r' : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (r i)} {h' : ∀ i, Measurable (r' i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
variable {χ : Weight} {L K η s : ℝ}

def slots : Set (Fin 6) := {i | i ≠ 5}
def keep : Set Species.Momentum := {y | y.1 ≠ 5}

theorem meas : MeasurableSet keep :=
  (Set.toFinite slots).measurableSet.preimage measurable_fst

def erase : Total →L[ℝ] Total := Mild.mask slots

theorem erase_ae (x : Total) : ⇑(erase x) =ᵐ[ν] (Mild.marked slots).indicator (⇑x) :=
  Mild.mask_ae slots x

theorem erase_eq (x : Total) : ∀ᵐ z ∂ν, erase x z = if z.2.1 = 5 then 0 else x z := by
  filter_upwards [erase_ae x] with z e
  rw [e]
  by_cases a : z.2.1 = 5 <;> simp [indicator,Mild.marked,slots,a]

def project : Cell →L[ℝ] Cell :=
  let U := keep
  let e : MeasurableSet U := meas
  let f := fun p : Cell => ((Lp.memLp p).indicator e.nullMeasurableSet).toLp _
  have h (p : Cell) : ⇑(f p) =ᵐ[Species.μ] U.indicator (⇑p) :=
    ((Lp.memLp p).indicator e.nullMeasurableSet).coeFn_toLp
  let T : Cell →ₗ[ℝ] Cell :=
    { toFun := f
      map_add' := by
        intro p q
        apply Lp.ext
        filter_upwards [h (p+q), h p,h q,Lp.coeFn_add (f p) (f q),Lp.coeFn_add p q]
          with z i j k l b
        rw [i,l,Pi.add_apply,j,k]
        by_cases a : z ∈ U
        · rw [indicator_of_mem a,indicator_of_mem a,indicator_of_mem a,b]; rfl
        simp [a]
      map_smul' := by
        intro r p
        apply Lp.ext
        filter_upwards [h (r • p),h p,Lp.coeFn_smul r (f p),Lp.coeFn_smul r p]
          with z i j k b
        change f (r • p) z = (r • f p) z
        rw [i, k, Pi.smul_apply, j]
        by_cases a : z ∈ U
        · rw [indicator_of_mem a,indicator_of_mem a,b]; rfl
        simp [a] }
  T.mkContinuous 1 fun p => by
    rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h p] with z i
    change ‖f p z‖ ≤ _
    rw [i]
    by_cases a : z ∈ U <;> simp [a]

theorem project_ae (x : Cell) : ⇑(project x) =ᵐ[Species.μ] keep.indicator (⇑x) :=
  ((Lp.memLp x).indicator meas.nullMeasurableSet).coeFn_toLp

theorem project_eq (x : Cell) :
    ∀ᵐ z ∂Species.μ, project x z = if z.1 = 5 then 0 else x z := by
  filter_upwards [project_ae x] with z e
  rw [e]
  by_cases a : z.1 = 5 <;> simp [indicator,keep,a]

theorem project_norm (x : Cell) : ‖project x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [project_eq x] with z q
  rw [q]
  split <;> simp

end Charged

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
