/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureBand

/-! # A region estimate independent of the cut perimeter -/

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

open Stability (packing packing_nonneg pack)

def fullCost (A B R G : ℝ) := packing (closedBall (0:Space) (R+1))*A + B * G

theorem full_nonneg {A B G : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) (g : 0 ≤ G) (R : ℝ) :
    0 ≤ fullCost A B R G := add_nonneg (mul_nonneg (packing_nonneg _) a) (mul_nonneg b g)

/-- Sum over any measurable subregion, allowing arbitrary partial cuts
of the pressure phases. The constants do not involve cut perimeter. -/
theorem integrate_region {A B R G : ℝ} (p : 1 ≤ Λ) (pw : 0 < w) (pr : 0 ≤ R)
    (a : 0 ≤ A) (g : 0 ≤ G) (f : Space → ℝ) (n : ∀ x, 0 ≤ f x)
    (m : Measurable f) (c : ∀ x, f x ≤ G)
    (d : volume.real (transitionZone v w Λ) ≤ B*(w+13)*Λ^2)
    {Ω : Set Space} (o : MeasurableSet Ω) (j : Ω ⊆ closedBall (0:Space) (Λ * R))
    (u : ∀ b ∈ Ω, Clear v w Λ 13 b → IntegrableOn f (ball b 1) ∧
      (∫ x in ball b 1, f x) ≤ A * (w/Λ)) :
    IntegrableOn f Ω ∧ (∫ x in Ω, f x) ≤ fullCost A B R G * (w+13) * Λ^2 := by
  let E := transitionZone v w Λ
  let O := closedBall (0:Space) (Λ * (R+1))
  have pl := zero_lt_one.trans_le p
  have i : Ω ⊆ O := j.trans (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) pl.le))
  have z : volume Ω ≠ ⊤ := (measure_mono j |>.trans_lt measure_closedBall_lt_top).ne
  have me : MeasurableSet E := isOpen_thickening.measurableSet

  have s : O \ (O \ (Ω \ E)) = Ω \ E := by
    have t : Ω \ E ⊆ O := sdiff_subset.trans i
    exact sdiff_sdiff_cancel_left t
  obtain ⟨F,hF⟩ := pack (D:=O) (E:=O \ (Ω \ E)) measure_closedBall_lt_top.ne (by
    rw [s]
    intro b hb y hy
    rw [mem_closedBall]
    have t := mem_closedBall.mp (j hb.1)
    exact (dist_triangle y b _).trans (by linarith only [t,p,mem_ball.mp hy]))
  have fs := hF.inside
  rw [s] at fs
  have jf := (Stability.bounded_integral z m n c).1
  have a₀ := hF.integral (o.diff me) s.ge n (mul_nonneg a (div_pos pw pl).le)
    (fun b hb => u b (fs hb).1 (fs hb).2)
  have b₀ : (∫ x in Ω ∩ E, f x) ≤ B*(w+13)*Λ^2*G := by
    have k : volume (Ω ∩ E) ≠ ⊤ :=
      (measure_mono inter_subset_left |>.trans_lt (lt_top_iff_ne_top.mpr z)).ne
    have ke : volume E ≠ ⊤ :=
      (expand_bounded pl (LaunchStress.faces_compact v).isBounded).thickening.measure_lt_top.ne
    exact (Stability.bounded_integral k m n c).2.trans
      (mul_le_mul_of_nonneg_right ((measureReal_mono inter_subset_right ke).trans d) g)

  refine ⟨jf,?_⟩
  have e : (∫ x in Ω, f x) = (∫ x in Ω \ E, f x) + ∫ x in Ω ∩ E, f x := by
    have j : Disjoint (Ω \ E) (Ω ∩ E) := disjoint_left.mpr fun _ hx hy => hx.2 hy.2
    rw [← setIntegral_union j (o.inter me)
      (jf.mono_set sdiff_subset) (jf.mono_set inter_subset_left),sdiff_union_inter]
  rw [e]
  refine (add_le_add a₀ b₀).trans ?_
  unfold O fullCost
  rw [pack_volume pl (by positivity)]
  have k : packing (closedBall (0:Space) (R+1)) * Λ^3 * (A * (w/Λ)) =
      packing (closedBall (0:Space) (R+1)) * A * w * Λ^2 := by field_simp
  rw [k]
  linarith only [mul_nonneg (mul_nonneg (packing_nonneg (closedBall (0:Space) (R+1))) a)
    (sq_nonneg Λ)]

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
