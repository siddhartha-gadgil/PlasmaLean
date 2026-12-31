/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedPulse

/-! # Projecting a smooth radial reference and its initial data -/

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

variable {a₀ : Preparation} {c e : ℝ} {x : Zone a₀ c 1} {W : Data}

def cut (χ : Weight) : Weight := fun i => if i = 5 then 0 else χ i

theorem trial (g : RadialTrial χ) : RadialTrial (cut χ) := by
  constructor
  · intro i
    rw [cut]
    split
    · exact contDiff_const
    · exact g.smooth _
  · intro i
    rw [cut]
    split
    · exact HasCompactSupport.zero
    · exact g.compact _
  intro i t z p q w
  rw [cut]
  split
  · rfl
  · exact g.isotropic i t z p q w

theorem bound {H : Species.Phase → ℝ} (h : Bound H η) :
    Bound ((Mild.marked slots).indicator H) η := by
  have m := h.mem.indicator (Mild.measurable_marked slots).nullMeasurableSet
  refine Bound.of_eLpNorm m ((eLpNorm_mono m.aestronglyMeasurable ?_).trans h.eLp) h.nonneg
  intro z
  by_cases p : z ∈ Mild.marked slots <;> simp [p]

theorem cut_eval (χ : Weight) (t : ℝ) :
    eval (cut χ) t = (Mild.marked slots).indicator (eval χ t) := by
  ext z
  by_cases p : z.2.1 = 5 <;> simp [eval,cut,Mild.marked,slots,p]

theorem cut_slope (χ : Weight) (t : ℝ) :
    timeSlope (cut χ) t = (Mild.marked slots).indicator (timeSlope χ t) := by
  ext z
  by_cases p : z.2.1 = 5 <;> simp [timeSlope,cut,Mild.marked,slots,p]

theorem launch_zero (x : Zone a₀ c 1) (e : ℝ) (W : Data) (z p : Space) :
    launch x e W (z,5,p) = 0 := rfl

theorem start_eq (u : ⇑x₀ =ᵐ[ν] launch x e W) :
    ⇑(erase x₀) =ᵐ[ν] launch x e W := by
  filter_upwards [u,erase_eq x₀] with z j a
  rw [a,j]
  split
  · rcases z with ⟨z,i,p⟩
    rename_i h
    change i = 5 at h
    rw [h,launch_zero]
  · rfl

theorem seed_eq (x : Zone a₀ c 1) (e : ℝ) (W : Data) :
    (Mild.marked slots).indicator (radialSeed x e W) = radialSeed x e W := by
  ext z
  by_cases p : z ∈ Mild.marked slots
  · rw [indicator_of_mem p]
  rw [indicator_of_notMem p]
  have h : z.2.1 = 5 := by_contra fun a => p a
  rw [radialSeed,piece,h]
  exact (part_zero (fun y _ => launch_zero x e W z.1 y) _).symm

theorem cut_sub (F G : Species.Phase → ℝ) :
    (Mild.marked slots).indicator (F-G) =
      (Mild.marked slots).indicator F - (Mild.marked slots).indicator G := by
  ext z
  by_cases p : z ∈ Mild.marked slots <;> simp [p]

theorem start (s : Bound (eval χ 0 - radialSeed x e W) η) :
    Bound (eval (cut χ) 0 - radialSeed x e W) η := by
  have u := bound s
  rw [cut_sub,seed_eq] at u
  rw [cut_eval]
  exact u

end Charged

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
