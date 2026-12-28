/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWave

/-! # Free transport on the interior of the Maxwell fan -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

variable {m t σ : ℝ}


/-- Signed side of the planar interface. The plus sign here means
particles arriving from x < 0, whose stream occupies the longer part
of the fan when their normal velocity is positive. -/
def sign (left : Bool) : ℝ := if left then 1 else -1

/-- Intersect the characteristics from one side with the open light cone.
For a fixed velocity it is immaterial which side receives the endpoint. -/
def window (left : Bool) (t w : ℝ) : Set ℝ :=
  if left then Ioo (-t) (t*w) else Ioo (t*w) t

theorem window_in (hm : 0 < m) (ht : 0 ≤ t) (left : Bool) (p : Space) :
    window left t (V m p 2) ⊆ Ioo (-t) t ∧
      volume.real (window left t (V m p 2)) = t * (1 + sign left * V m p 2) := by
  have u : |V m p 2| ≤ 1 := (PiLp.norm_apply_le _ _).trans (V_bound hm p)
  have l : -t ≤ t * V m p 2 := by nlinarith [(abs_le.mp u).1]
  have r : t * V m p 2 ≤ t := by nlinarith [(abs_le.mp u).2]
  cases left
  · refine ⟨Ioo_subset_Ioo l le_rfl,?_⟩
    simp [window,sign,volume_real_Ioo,max_eq_left (sub_nonneg.mpr r)]
    ring
  refine ⟨Ioo_subset_Ioo le_rfl r,?_⟩
  change volume.real (Ioo (-t) (t * V m p 2)) = t * (1 + 1 * V m p 2)
  rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr l)]
  ring

/-- First Lorentz source at fixed momentum integrated over the part
of the fan occupied by the free-streamed initial distribution. -/
def beam (m : ℝ) (left : Bool) (X Y : Space) (t : ℝ) (p : Space) :=
  ∫ x in window left t (V m p 2), response m
    (Planar.Line.electric (step X Y) 0 (t,x))
    (Planar.Line.magnetic (step X Y) 0 (t,x)) p

def kernel (m σ : ℝ) (E B p : Space) := (1 + σ*V m p 2) * response m E B p

theorem beam_eq (hm : 0 < m) (ht : 0 ≤ t) (left : Bool) (X Y p : Space) :
    beam m left X Y t p = t * kernel m (sign left) (fanE X Y) (fanB X Y) p := by
  obtain ⟨sub,len⟩ := window_in hm ht left p
  unfold beam
  calc
    _ = ∫ _x in window left t (V m p 2), response m (fanE X Y) (fanB X Y) p := by
      apply setIntegral_congr_fun (by cases left <;> simp [window,measurableSet_Ioo])
      intro x hx
      obtain ⟨e,b⟩ := fan X Y (sub hx).1 (sub hx).2
      simp only [e,b]
    _ = _ := by rw [setIntegral_const,len,smul_eq_mul,mul_assoc]; rfl

/-- Integrating the free-streamed Lorentz source in time gives the
exact quadratic response of this frozen-source model. -/
theorem beam_time (hm : 0 < m) (ht : 0 ≤ t) (left : Bool) (X Y p : Space) :
    (∫ s in (0:ℝ)..t, beam m left X Y s p) =
      t^2/2 * kernel m (sign left) (fanE X Y) (fanB X Y) p := by
  let C := kernel m (sign left) (fanE X Y) (fanB X Y) p
  calc
    _ = ∫ s in (0:ℝ)..t, s * C := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact beam_eq hm hs.1 left X Y p
    _ = _ := by rw [intervalIntegral.integral_mul_const,integral_id,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero]

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
