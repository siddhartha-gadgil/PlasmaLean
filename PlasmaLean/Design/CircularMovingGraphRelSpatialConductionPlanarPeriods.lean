/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarImpulse

/-! # Two-interface cancellation in the frozen streaming model -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

variable {m t σ : ℝ}


variable {a : Rel.Kernel.Preparation} {c : ℝ}
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)

/-- In planar coordinates the transverse response uses only the first
tangential magnetic component. A line-element factor can be absorbed
into that component because the response is linear in the fields. -/
def circulation (X : ℝ → Space) := ∫ s in (0:ℝ)..2*π, X s 0

def sumImpulse (e t : ℝ) (X Y W Z : ℝ → Space) :=
  ∫ s in (0:ℝ)..2*π, impulse x e true (X s) (Y s) t +
    impulse y e false (X s) (Y s) t + impulse y e true (W s) (Z s) t

def Readable (X : ℝ → Space) :=
  IntervalIntegrable (fun s => X s 0) volume 0 (2*π)

variable {X Y W Z : ℝ → Space}

/-- The three contributions come from core and shell at the first
interface and shell alone at the second. This identity isolates the two
residuals which must vanish to conclude cancellation of the shell. -/
theorem sum_eq (e : ℝ) (ht : 0 ≤ t) (ix : Readable X) (iy : Readable Y)
    (iw : Readable W) (iz : Readable Z) :
    sumImpulse x y e t X Y W Z = t^2/4 *
      (total x e * circulation Y - reduced x e * circulation X +
        reduced y e * (circulation Y - circulation W) +
        total y e * (circulation Z - circulation X)) := by
  unfold Readable at ix iy iw iz
  let F := fun s => total x e * Y s 0 - reduced x e * X s 0
  let G := fun s => reduced y e * Y s 0 - total y e * X s 0
  let J := fun s => total y e * Z s 0 - reduced y e * W s 0
  have fi : IntervalIntegrable F volume 0 (2*π) := (iy.const_mul _).sub (ix.const_mul _)
  have gi : IntervalIntegrable G volume 0 (2*π) := (iy.const_mul _).sub (ix.const_mul _)
  have ji : IntervalIntegrable J volume 0 (2*π) := (iz.const_mul _).sub (iw.const_mul _)
  unfold sumImpulse
  simp_rw [from_left x e ht,from_right y e ht,from_left y e ht]
  rw [intervalIntegral.integral_add ((fi.const_mul _).add (gi.const_mul _)) (ji.const_mul _),
    intervalIntegral.integral_add (fi.const_mul _) (gi.const_mul _)]
  simp only [F,G,J,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub (iy.const_mul _) (ix.const_mul _),
    intervalIntegral.integral_sub (iy.const_mul _) (ix.const_mul _),
    intervalIntegral.integral_sub (iz.const_mul _) (iw.const_mul _)]
  simp only [intervalIntegral.integral_const_mul,circulation]
  ring

/-- Under matching signed intermediate periods, the two shell terms
cancel. A nonzero intermediate period gives a nonzero first response.
This criterion makes no assertion that the matching identity already
holds on a particular corrected device. -/
theorem remaining {e : ℝ} (he : e ≠ 0) (ht : 0 < t)
    (ix : Readable X) (iy : Readable Y) (iw : Readable W) (iz : Readable Z)
    (zero : circulation X = 0) (outer : circulation Z = 0)
    (matchPeriod : circulation Y = circulation W) (nz : circulation Y ≠ 0) :
    sumImpulse x y e t X Y W Z = t^2/4 * total x e * circulation Y ∧
    sumImpulse x y e t X Y W Z ≠ 0 := by
  have p := total_pos x he
  rw [sum_eq x y e ht.le ix iy iw iz,zero,outer,← matchPeriod]
  simp only [sub_self,mul_zero,sub_zero,add_zero,mul_assoc]
  exact ⟨True.intro,mul_ne_zero (by positivity) (mul_ne_zero p.ne' nz)⟩

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
