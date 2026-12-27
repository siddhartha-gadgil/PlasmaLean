/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpinParts
public import PlasmaLean.Design.CircularMovingGraphRelColumnSpinBound

/-! # Local square-integrable angular derivatives of the planar solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace WeakSpin

open Translate

/-- An angular derivative in a compact region, extended to all phase space.
The exceptional times may depend on the smooth test. -/
structure Rep (T : ℝ) (K : Set Y) (j : Fin 3) (F : ℝ → Y → ℝ) (G : ℝ × Y → ℝ) : Prop where
  meas : Measurable G
  square : MemLp G 2 volume
  slices : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (fun y => G (t,y))
  identity : ∀ φ : Y → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ K →
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (∫ y, φ y * G (t,y)) = -(∫ y, rotation j φ y * F t y)

variable {K : Set Y} {j : Fin 3}

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

theorem realize (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (k : IsCompact K) (away : ∀ x ∈ K, x.2 ≠ 0)
    (i : Fin 6) (pos : 0 < rate i) (j : Fin 3) :
    ∃ G, Rep T K j (speciesPhase r i) G := by
  obtain ⟨b,hb⟩ := spin_bound r rate p law k away
  obtain ⟨C,_,c⟩ := hb i pos
  let U := fun n => averaged r i (b.a n*b.δ n) (b.δ n)
  let V := fun n t => rotation j (U n t)
  have pa n := mul_pos (b.window n).1 (b.positive n)
  have v (n) : Confined T (V n) :=
    (confined_phase r i).first (rectangle_smooth _ _) (rectangle_compact (pa n) (b.positive n))
      (species_local r i) (Confined.spatial (tangent_smooth j).continuous)
  obtain ⟨s,hs,G,mg,g,a⟩ := extract (σ:=zone T K) (C:=C)
    (fun n => Function.uncurry (V n)) (fun n => (v n).meas) (by
      filter_upwards [c] with n y
      exact ⟨(y j).1,(integral_prod _ (y j).1).trans_le (y j).2⟩)
  have l : Tendsto (fun n => ∫ t in Ioc 0 T, ∫ y in K, |U n t y - speciesPhase r i t y|)
      atTop (𝓝 0) := by simpa only [pow_one,U,averaged,ScalePath.k] using b.phase r i k (Or.inl rfl)
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact k.measure_lt_top⟩
  let A := Ioc (0:ℝ) T ×ˢ K
  have m : MeasurableSet A := measurableSet_Ioc.prod k.measurableSet
  have eq : zone T K = volume.restrict A := Measure.prod_restrict _ _
  refine ⟨A.indicator G,mg.indicator m,(memLp_indicator_iff_restrict m.nullMeasurableSet).mpr
    (eq ▸ g),?_,?_⟩
  · have e : IntegrableOn G A := by rw [IntegrableOn,← eq]; exact g.integrable (by norm_num)
    exact ae_restrict_of_ae (μ:=volume) (e.integrable_indicator m).prod_right_ae
  intro φ d h
  have w := parts (U:=U ∘ s) (j:=j) k (confined_phase r i)
    (fun n => confined_average r i (pa _) (b.positive _))
    (fun n t => sweep_smooth (species_local r i t) (rectangle_smooth _ _)
      (rectangle_compact (pa _) (b.positive _))) (fun n => v (s n))
    (l.comp hs.tendsto_atTop) g a d h
  filter_upwards [w,ae_restrict_mem measurableSet_Ioc] with t ht et
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=K) (μ:=volume)
      (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (mt (@h y) hy)]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=K) (μ:=volume)
      (fun y hy => by simp [rotation,fderiv_of_notMem_tsupport ℝ (mt (@h y) hy)]),
    ← ht]
  exact setIntegral_congr_fun k.measurableSet fun y hy => by
    rw [indicator_of_mem (show (t,y) ∈ A from ⟨et,hy⟩)]

end WeakSpin

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
