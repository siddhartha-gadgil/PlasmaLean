/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateSmooth

/-! # Local drift commute error for the two traveling fronts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {K : Set (ℝ × Y)} {F : ℝ × Y → ℝ}

theorem combine {A B G : (ℝ × Y) → Y → ℝ}
    (m : Measurable (Function.uncurry G)) (eq : ∀ z u, G z u = A z u + B z u)
    (l : ∀ᵐ z ∂volume.restrict K, Integrable (A z))
    (h : ∀ᵐ z ∂volume.restrict K, Integrable (B z))
    (a : IntegrableOn (fun z => |∫ u, A z u|) K)
    (b : IntegrableOn (fun z => |∫ u, B z u|) K) :
    (∀ᵐ z ∂volume.restrict K, Integrable (G z)) ∧
      IntegrableOn (fun z => |∫ u, G z u|) K ∧
      (∫ z in K, |∫ u, G z u|) ≤ (∫ z in K, |∫ u, A z u|) + ∫ z in K, |∫ u, B z u| := by
  have w : ∀ᵐ z ∂volume.restrict K, Integrable (G z) ∧
      |∫ u, G z u| ≤ |∫ u, A z u| + |∫ u, B z u| := by
    filter_upwards [l,h] with z r s
    rw [funext (eq z),integral_add r s]
    exact ⟨r.add s,abs_add_le _ _⟩
  have md : Measurable (fun z => |∫ u, G z u|) := by
    simp only [← Real.norm_eq_abs]
    exact m.stronglyMeasurable.integral_prod_right.measurable.norm
  have j : IntegrableOn (fun z => |∫ u, G z u|) K :=
    (a.add b).mono' md.aestronglyMeasurable (w.mono fun _ q => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact q.2)
  exact ⟨w.mono fun _ q => q.1,j,(integral_mono_ae j (a.add b)
    (w.mono fun _ q => q.2)).trans_eq (integral_add a b)⟩

variable (r : Realization T e M P D Z L d par angle H l r₀)

def signalCorrection (i : Fin 6) (a : ℝ) (F : ℝ × Y → ℝ) :=
  correction a (fun z u => along r i z - along r i (shift z u)) F

theorem signalCorrection_meas (i : Fin 6) (a δ : ℝ) (mf : Measurable F) :
    Measurable (Function.uncurry (signalCorrection r i a F δ)) := by
  have h : Measurable (Function.uncurry (fun z u => along r i z - along r i (shift z u))) :=
    ((along_meas r i).comp measurable_fst).sub ((along_meas r i).comp shift_cont.measurable)
  exact (derivative_meas h a δ).mul
    ((mf.comp shift_cont.measurable).sub (mf.comp measurable_fst))

theorem signalCorrection_split (i : Fin 6) (a δ : ℝ) (z : ℝ × Y) (u : Y) :
    signalCorrection r i a F δ z u =
      correction a (remainder r i) F δ z u +
        correction a (fun x v => (0,jump e H i x v)) F δ z u := by
  unfold signalCorrection correction remainder
  rw [← add_mul,← map_add,sub_add_cancel]

/-- First fix an aspect ratio, then take the momentum scale to zero.
The error left over from the two traveling fronts costs at most C times
the aspect ratio, uniformly as that ratio tends to zero. -/
theorem signal_compact (i : Fin 6) (k : IsCompact K) (t : ∀ z ∈ K, z.1 ∈ Icc 0 T)
    {N : ℝ} (mf : Measurable F) (pn : 0 ≤ N)
    (b : ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Y), |F z| ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ ε > (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ),
      let G := signalCorrection r i a F δ
      (∀ᵐ z ∂volume.restrict K, Integrable (G z)) ∧
        IntegrableOn (fun z => |∫ u, G z u|) K ∧
        (∫ z in K, |∫ u, G z u|) ≤ ε + C*a := by
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume))] at b
  obtain ⟨C,p,g⟩ := jump_estimate r k i t mf pn b
  refine ⟨C,p,?_⟩
  intro a ha ε hε
  have h := regular r i k t measurableSet_Icc t mf b ha.1 ha.2
  filter_upwards [self_mem_nhdsWithin,h.defined,h.limit.eventually_lt_const hε]
    with δ pd j m
  simp only [pow_one] at j m
  obtain ⟨l,n,o⟩ := g a δ ha.1 pd
  obtain ⟨v,w,y⟩ := combine (signalCorrection_meas r i a δ mf)
    (signalCorrection_split r i a δ) j.1 l j.2 n
  exact ⟨v,w,y.trans (add_le_add m.le o)⟩

/-- The actual transport commutator on the full time slab, in the same
order of integration as the weak time trace. -/
theorem signal (i : Fin 6) {A : Set Y} (k : IsCompact A)
    {N : ℝ} (mf : Measurable F) (pn : 0 ≤ N)
    (b : ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Y), |F z| ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ ε > (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ),
      let G := fun z : ℝ × Y => driftError (fun y => F (z.1,y)) (rectangle (a*δ) δ)
        (lineField e (signalE r) (signalB r) i z.1) z.2
      IntegrableOn (fun z => |G z|) (Ioc 0 T ×ˢ A) ∧
        (∫ t in Ioc 0 T, ∫ y in A, |G (t,y)|) ≤ ε + C*a := by
  obtain ⟨C,p,h⟩ := signal_compact r i ((isCompact_Icc (a:=0) (b:=T)).prod k)
    (fun _ hz => hz.1) mf pn b
  refine ⟨C,p,?_⟩
  intro a ha ε hε
  filter_upwards [h a ha ε hε] with δ j
  intro G
  have s : IntegrableOn (fun z => |G z|) (Icc 0 T ×ˢ A) := j.2.1
  refine ⟨s.mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl),?_⟩
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume))]
  exact (setIntegral_prod (fun z => |G z|) s).symm.le.trans j.2.2

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
