/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateDrift

/-! # Removing zero-mean terms and restricting to local time slabs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

variable {F : ℝ × Y → ℝ} {n : ℕ} {K : Set (ℝ × Y)} {η δ M L a : ℝ}
    {D : ℝ → (ℝ × Y) → Y → ℝ} {V : (ℝ × Y) → Y → Y} {b : ℝ × Y → Y}

theorem Vanishes.congr (h : Vanishes K n D) {E : ℝ → (ℝ × Y) → Y → ℝ}
    (e : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂volume.restrict K, D δ z =ᵐ[volume] E δ z) :
    Vanishes K n E := by
  constructor
  · filter_upwards [h.defined,e] with δ o j
    refine ⟨?_,Integrable.congr o.2 ?_⟩
    · exact (o.1.and j).mono fun _ w => w.1.congr w.2
    exact j.mono fun z w => congrArg (fun x : ℝ => |x|^n) (integral_congr_ae w)
  · apply h.limit.congr'
    filter_upwards [e] with δ j
    exact integral_congr_ae (j.mono fun z w =>
      congrArg (fun x : ℝ => |x|^n) (integral_congr_ae w))

/-- Recover the unmodified input integral when the coefficient has zero
mean against the differentiated kernel at almost every center. -/
theorem Vanishes.unsubtract {D : ℝ → (ℝ × Y) → Y → ℝ}
    (h : Vanishes K n (fun δ z u => D δ z u * (F (shift z u) - F z)))
    (mean : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂volume.restrict K,
      Integrable (D δ z) ∧ (∫ u, D δ z u) = 0) :
    Vanishes K n (fun δ z u => D δ z u * F (shift z u)) := by
  have b : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂volume.restrict K,
      Integrable (fun u => D δ z u * F (shift z u)) ∧
      (∫ u, D δ z u * (F (shift z u) - F z)) = ∫ u, D δ z u * F (shift z u) := by
    filter_upwards [h.defined,mean] with δ i j
    filter_upwards [i.1,j] with z l e
    have a := e.1.mul_const (F z)
    have r : Integrable (fun u => D δ z u * F (shift z u)) :=
      (l.add a).congr (ae_of_all _ fun u => by simp only [Pi.add_apply,mul_sub,sub_add_cancel])
    refine ⟨r,?_⟩
    simp_rw [mul_sub]
    rw [integral_sub r a,integral_mul_const,e.2,zero_mul,sub_zero]
  constructor
  · filter_upwards [h.defined,b] with δ o j
    exact ⟨j.mono fun _ w => w.1,Integrable.congr o.2 (j.mono fun _ w =>
      congrArg (fun x : ℝ => |x|^n) w.2)⟩
  · apply h.limit.congr'
    filter_upwards [b] with δ j
    exact integral_congr_ae (j.mono fun _ w => congrArg (fun x : ℝ => |x|^n) w.2)

/-- A time-only cutoff makes an a.e. slab bound available on every
collar, without changing any translated input on the slab. -/
theorem time_collar {I : Set ℝ} (mi : MeasurableSet I) (mf : Measurable F)
    (i : ∀ᵐ z ∂(volume.restrict I).prod (volume : Measure Y), |F z| ≤ M) :
    ∃ G : ℝ × Y → ℝ, Measurable G ∧ (∀ z : ℝ × Y, z.1 ∈ I → G z = F z) ∧
    ∀ K : Set (ℝ × Y), IsCompact K → ∀ (η : ℝ) (n : ℕ),
      MemLp G n (volume.restrict (cthickening η K)) := by
  let A := I ×ˢ (univ : Set Y)
  have ma : MeasurableSet A := mi.prod MeasurableSet.univ
  let G := A.indicator F
  have mg : Measurable G := mf.indicator ma
  have r : (volume.restrict I).prod (volume : Measure Y) =
      (volume : Measure (ℝ × Y)).restrict A := by
    change _ = ((volume : Measure ℝ).prod (volume : Measure Y)).restrict (I ×ˢ univ)
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [r,ae_restrict_iff' ma] at i
  have ig : ∀ᵐ z, |G z| ≤ max M 0 := by
    filter_upwards [i] with z hz
    by_cases j : z ∈ A
    · rw [show G z = F z from indicator_of_mem j F]
      exact le_max_of_le_left (hz j)
    rw [show G z = 0 from indicator_of_notMem j F,abs_zero]
    exact le_max_right _ _
  refine ⟨G,mg,fun z hz => indicator_of_mem (show z ∈ A from ⟨hz,mem_univ _⟩) F,?_⟩
  exact fun _ k _ n => bounded_collar mg k (ae_restrict_of_ae ig) n

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
