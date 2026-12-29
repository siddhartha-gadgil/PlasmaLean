/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularStream

/-! # A C¹ compact test with the prescribed angular and first-order terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
    {φ χ : Weight}

variable {r : Preparation} {c e R₀ C K : ℝ} {Ω : Set Space}
  {x : Zone r c 1} {W : Data} {F : Phase → ℝ}
  (l : SpatialLaunch x e R₀ C K Ω W)
  {α : Fin 6 → ℝ} (hp : ∀ i, 0 ≤ α i)
  (v : TestProfile F) {ε s : ℝ} (j : 0 < ε)


include l hp v j in
theorem reference_smooth (i : Fin 6) :
    ContDiff ℝ 1 (testShift (angular x e W (fun i r => α i/r^3)) F ε i) :=
  shift_smooth v j (fun _ hs => angular_joint l hp hs) i

include l v j in
theorem reference_compact (ν₀ : Fin 6 → ℝ → ℝ) (i : Fin 6) :
    HasCompactSupport (testShift (angular x e W ν₀) F ε i) := by
  obtain ⟨A,_,h⟩ := angular_cylinder l
  exact shift_compact v j (cylinder_compact A R₀) (fun s z d => (h ν₀ s z d).1) i

include j in
theorem reference_speed (x : Zone r c 1) (e : ℝ) (W : Data)
    (F : Phase → ℝ) (ν₀ : Fin 6 → ℝ → ℝ) (h : s ∈ Ioo (0:ℝ) 1)
    (z : Phase) :
    HasDerivAt (fun t => eval (testShift (angular x e W ν₀) F ε) t z)
      ((speed x e W ν₀ (s+ε) + F) z) s := by
  have d := (speed_ode x e W ν₀ (s+ε) z).comp_add_const s ε
  have u : HasDerivAt (fun t : ℝ => t * F z) (F z) s := by
    simpa only [one_mul] using (hasDerivAt_id' s).mul_const (F z)
  apply (d.add u).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with t ht
  rw [shift_eval _ _ j (Ioo_subset_Icc_self ht)]
  rfl

include l hp v j

theorem reference_stream (h : s ∈ Ioo (0:ℝ) 1) (D H : Flight.Field) :
    let rate := fun (i : Fin 6) (r : ℝ) => α i/r^3
    let X := angular x e W rate
    eval (stream masses (charges e) D H (testShift X F ε)) s =
      (speed x e W rate (s+ε) + F) +
        (advect e (D.val s) (H.val s) (X (s+ε)) + s • advect e (D.val s) (H.val s) F) := by
  intro rate X
  rw [stream_split (reference_smooth l hp v j) (reference_speed j x e W F rate h),
    shift_eval _ _ j (Ioo_subset_Icc_self h),
    advect_linear (angular_test l hp (add_pos h.1 j)) v]

theorem reference_defect {a : Source (charges e) T ρ M N P G}
    (h : s ∈ Ioo (0:ℝ) 1) (D H : Flight.Field)
    (δ : ℝ) (f : ℝ → Total) (C₀ : Phase → ℝ) (I : Space → Space) :
    let rate := fun (i : Fin 6) (r : ℝ) => α i/r^3
    let X := angular x e W rate
    let A := advect e (D.val s) (H.val s)
    let Y := advect e 0 I (launch x e W)
    defect a rate masses D H δ f (testShift X F ε) s =
      (collision a s (f s) - C₀) + (C₀ - Y - F) +
      (jump rate δ (X (s+ε)) - speed x e W rate (s+ε)) -
      (A (X (s+ε)) - Y) + s • (jump rate δ F - A F) := by
  intro rate X A Y
  rw [defect,reference_stream l hp v j h,shift_eval _ _ j (Ioo_subset_Icc_self h),
    jump_linear,smul_sub]
  unfold A Y X collision Discrepancy.Comparison.reaction
  abel

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
