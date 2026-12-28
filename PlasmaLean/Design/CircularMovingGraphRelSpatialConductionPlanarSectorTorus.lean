/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorPeriod

/-! # Integrating nonconstant toroidal response coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}


local instance : IsFiniteMeasure angles := by unfold angles; infer_instance

variable {F : ℕ → (ℝ × ℝ) → ℝ → ℝ} {g : (ℝ × ℝ) → ℝ → ℝ}
    {A B : (ℝ × ℝ) → ℝ} {J K : ℝ}

/-- The two angular integrals need not have constant coefficients in
each individual row. For example the two faces can use different lifts
of longitude, with the same total weight in one period. -/
theorem full_angular_reading (time : 0 < T) (nn : 0 ≤ K)
    (read : ∀ q, Reading T (A q) (B q) (fun n => F n q) (g q))
    (me : ∀ n, Measurable (Function.uncurry (F n)))
    (first : ∀ n, ∀ q ∈ angularBox, ∀ t, |F n q t| ≤ J)
    (last : ∀ q ∈ angularBox, A q ≤ K) :
    ∃ G, Reading T (K * angles.real univ * angles.real univ)
      (∫ φ, ∫ s, B (s,φ) ∂angles ∂angles)
      (fun n t => ∫ q, F n q t ∂angles.prod angles) G := by
  let c (φ : ℝ) := max 0 (min φ (2*π))
  have inside (φ : ℝ) : c φ ∈ Icc (0:ℝ) (2*π) :=
    ⟨le_max_left _ _,max_le two_pi_pos.le (min_le_right _ _)⟩
  have eq : c =ᵐ[angles] id := by
    filter_upwards [angles_ae] with φ h
    rw [show c φ = _ from rfl]
    unfold c
    rw [min_eq_left h.2,max_eq_right h.1]
    rfl
  let H (n : ℕ) (φ : ℝ) := angularSum (fun s => F n (s,c φ))
  let b (φ : ℝ) := ∫ s, B (s,c φ) ∂angles
  let h (φ : ℝ) := angularSum (fun s => clamped T (g (s,c φ)))
  have row (φ : ℝ) : AngularFamily T J K (fun s => A (s,c φ)) (fun s => B (s,c φ))
      (fun n s => F n (s,c φ)) (fun s => g (s,c φ)) := by
    refine ⟨time,nn,fun _ => read _,?_,?_,?_⟩
    · exact fun n => (me n).comp (show Measurable (fun z : ℝ × ℝ => ((z.1,c φ),z.2)) by fun_prop)
    · exact fun n s hs t _ => first n (s,c φ) ⟨hs,inside _⟩ t
    exact fun s hs => last (s,c φ) ⟨hs,inside _⟩
  have col : AngularFamily T (J * angles.real univ) (K * angles.real univ)
      (fun _ => K * angles.real univ) b H h := by
    refine ⟨time,mul_nonneg nn measureReal_nonneg,fun φ => (row φ).integrated,?_,?_,fun _ _ => le_rfl⟩
    · intro n
      let y (z : ℝ × ℝ) (s : ℝ) := F n (s,c z.1) z.2
      have d : Continuous (fun z : (ℝ × ℝ) × ℝ => ((z.2,c z.1.1),z.1.2)) := by unfold c; fun_prop
      have k : Measurable (Function.uncurry y) := (me n).comp d.measurable
      exact k.stronglyMeasurable.integral_prod_right.measurable
    intro n φ _ t _
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [angles_ae] with s hs
    rw [Real.norm_eq_abs]
    exact first n (s,c φ) ⟨hs,inside _⟩ t
  have primitive (n : ℕ) : angularSum (H n) =
      (fun t => ∫ q, F n q t ∂angles.prod angles) := by
    funext t
    have m : Measurable (fun q => F n q t) :=
      (me n).comp (show Measurable (fun q : ℝ × ℝ => (q,t)) by fun_prop)
    have a : Integrable (fun q => F n q t) (angles.prod angles) :=
      Integrable.of_bound m.aestronglyMeasurable J
        (angles_box.mono fun q k => (Real.norm_eq_abs _).trans_le (first n q k t))
    rw [integral_prod_symm _ a]
    refine integral_congr_ae ?_
    filter_upwards [eq] with φ he
    unfold H angularSum
    rw [he]
    rfl
  have k := col.integrated
  have coeff : (∫ φ, b φ ∂angles) = ∫ φ, ∫ s, B (s,φ) ∂angles ∂angles := by
    refine integral_congr_ae ?_
    filter_upwards [eq] with φ he
    unfold b
    rw [he]
    rfl
  simp_rw [primitive,coeff] at k
  exact ⟨_,k⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
