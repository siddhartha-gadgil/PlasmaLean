/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarColumnPair

/-! # Integrating a local reading over both torus angles -/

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

/-- Both angles are integrated over one period. The open endpoints
choose a single measurable representative of each geometric point. -/
def angularBox : Set (ℝ × ℝ) := Icc 0 (2*π) ×ˢ Icc 0 (2*π)

theorem angularBox_compact : IsCompact angularBox := isCompact_Icc.prod isCompact_Icc

theorem angles_ae : ∀ᵐ φ ∂angles, φ ∈ Icc (0:ℝ) (2*π) :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs

theorem angles_mass : angles.real univ = 2*π := by
  rw [angles,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal two_pi_pos.le]

variable {F : ℕ → (ℝ × ℝ) → ℝ → ℝ} {g : (ℝ × ℝ) → ℝ → ℝ}
    {A B : (ℝ × ℝ) → ℝ} {J K b : ℝ}

private def stay (φ : ℝ) := max 0 (min φ (2*π))

private theorem stay_mem (φ : ℝ) : stay φ ∈ Icc 0 (2*π) :=
  ⟨le_max_left _ _,max_le two_pi_pos.le (min_le_right _ _)⟩

private theorem stay_eq {φ : ℝ} (a : φ ∈ Icc 0 (2*π)) : stay φ = φ := by
  rw [stay,min_eq_left a.2,max_eq_right a.1]

private def ringSum (F : (ℝ × ℝ) → ℝ → ℝ) (φ : ℝ) :=
  angularSum (fun s => F (s,stay φ))

private theorem ring_meas {f : (ℝ × ℝ) → ℝ → ℝ} (m : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (ringSum f)) := by
  let y (z : ℝ × ℝ) (s : ℝ) := f (s,stay z.1) z.2
  have c : Continuous (fun z : (ℝ × ℝ) × ℝ => ((z.2,stay z.1.1),z.1.2)) := by
    unfold stay
    fun_prop
  have k : Measurable (Function.uncurry y) := m.comp c.measurable
  exact k.stronglyMeasurable.integral_prod_right.measurable

private theorem ring_reading (time : 0 < T) (nn : 0 ≤ K)
    (read : ∀ q, Reading T (A q) (B q) (fun n => F n q) (g q))
    (me : ∀ n, Measurable (Function.uncurry (F n)))
    (first : ∀ n, ∀ q ∈ angularBox, ∀ t ∈ Icc 0 T, |F n q t| ≤ J)
    (last : ∀ q ∈ angularBox, A q ≤ K)
    (period : ∀ φ, (∫ s, B (s,φ) ∂angles) = b) :
    ∃ G : ℝ → ℝ, Reading T (K * angles.real univ * angles.real univ)
      (2*π*b) (fun n => angularSum (ringSum (F n))) G := by
  let H (φ s : ℝ) := g (s,stay φ)
  have row (φ : ℝ) : AngularFamily T J K (fun s => A (s,stay φ)) (fun s => B (s,stay φ))
      (fun n s => F n (s,stay φ)) (H φ) := by
    refine ⟨time,nn,fun s => read _,?_,?_,?_⟩
    · exact fun n => (me n).comp (show Measurable (fun z : ℝ × ℝ => ((z.1,stay φ),z.2)) by fun_prop)
    · exact fun n s hs => first n (s,stay φ) ⟨hs,stay_mem _⟩
    exact fun s hs => last (s,stay φ) ⟨hs,stay_mem _⟩
  have col : AngularFamily T (J * angles.real univ) (K * angles.real univ)
      (fun _ => K * angles.real univ) (fun _ => b) (fun n => ringSum (F n))
      (fun φ => angularSum fun s => clamped T (H φ s)) := by
    refine ⟨time,mul_nonneg nn (measureReal_nonneg),?_,fun n => ring_meas (me n),?_,fun _ _ => le_rfl⟩
    · intro φ
      have k := (row φ).integrated
      rw [period] at k
      exact k
    intro n φ _ t ht
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [angles_ae] with s hs
    rw [Real.norm_eq_abs]
    exact first n (s,stay φ) ⟨hs,stay_mem _⟩ t ht
  have k := col.integrated
  rw [integral_const,smul_eq_mul,angles_mass] at k
  rw [angles_mass]
  exact ⟨_,k⟩

theorem angles_box : ∀ᵐ q ∂angles.prod angles, q ∈ angularBox :=
  (Measure.quasiMeasurePreserving_fst.ae angles_ae).and
    (Measure.quasiMeasurePreserving_snd.ae angles_ae)

theorem torus_reading (time : 0 < T) (nn : 0 ≤ K)
    (read : ∀ q, Reading T (A q) (B q) (fun n => F n q) (g q))
    (me : ∀ n, Measurable (Function.uncurry (F n)))
    (first : ∀ n, ∀ q ∈ angularBox, ∀ t, |F n q t| ≤ J)
    (last : ∀ q ∈ angularBox, A q ≤ K)
    (period : ∀ φ, (∫ s, B (s,φ) ∂angles) = b) :
    ∃ G : ℝ → ℝ, Reading T (K * angles.real univ * angles.real univ)
      (2*π*b) (fun n t => ∫ q, F n q t ∂angles.prod angles) G := by
  obtain ⟨G,i⟩ := ring_reading time nn read me (fun n q h t _ => first n q h t) last period
  have eq (n : ℕ) : angularSum (ringSum (F n)) =
      (fun t => ∫ q, F n q t ∂angles.prod angles) := by
    funext t
    have m : Measurable (fun q => F n q t) :=
      (me n).comp (show Measurable (fun q : ℝ × ℝ => (q,t)) by fun_prop)
    have a : Integrable (fun q => F n q t) (angles.prod angles) :=
      Integrable.of_bound m.aestronglyMeasurable J
        (angles_box.mono fun q h => (Real.norm_eq_abs _).trans_le (first n q h t))
    rw [integral_prod_symm _ a]
    refine integral_congr_ae ?_
    filter_upwards [angles_ae] with φ h
    rw [ringSum,stay_eq h]
    rfl
  simp_rw [eq] at i
  exact ⟨_,i⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
