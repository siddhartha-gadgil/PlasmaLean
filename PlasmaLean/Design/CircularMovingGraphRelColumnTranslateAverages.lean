/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslatePath

/-! # Approximation by rectangular averages with changing aspect ratio -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

variable {T N : ℝ} {n : ℕ} {K : Set (ℝ × Y)} {G : ℝ → Y → ℝ}

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

theorem variable_shrinks {a : ℝ → ℝ} (h : ∀ δ, a δ ∈ Ioc (0:ℝ) 1) :
    Shrinking (fun δ => rectangle (a δ*δ) δ) 1 := by
  have j (δ : ℝ) := rectangle_shrinks (h δ).1 (h δ).2
  exact ⟨zero_le_one,fun δ => (j δ).measurable δ,fun δ => (j δ).integrable δ,
    fun δ => (j δ).nonneg δ,fun δ => (j δ).off δ,fun δ => (j δ).mass δ⟩

/-- Arbitrarily varying the aperture, in particular choosing it after
the scale, still gives a uniform limit. -/
theorem uniform_ratio {P : ℝ → ℝ → Prop}
    (h : ∀ a : ℝ → ℝ, (∀ δ, a δ ∈ Ioc (0:ℝ) 1) → ∀ᶠ δ in 𝓝[>] (0:ℝ), P (a δ) δ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ a ∈ Ioc (0:ℝ) 1, P a δ := by
  have c (δ : ℝ) : ∃ a ∈ Ioc (0:ℝ) 1, P a δ → ∀ y ∈ Ioc (0:ℝ) 1, P y δ := by
    by_cases v : ∀ y ∈ Ioc (0:ℝ) 1, P y δ
    · exact ⟨1,⟨zero_lt_one,le_rfl⟩,fun _ => v⟩
    push Not at v
    obtain ⟨a,j,l⟩ := v
    exact ⟨a,j,fun t => (l t).elim⟩
  choose a w b using c
  exact (h a w).mono b

theorem ScalePath.of_ratio (b : ScalePath) {f : ℝ → ℝ → ℝ}
    (h : ∀ a : ℝ → ℝ, (∀ δ, a δ ∈ Ioc (0:ℝ) 1) →
      Tendsto (fun δ => f (a δ) δ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun n => f (b.a n) (b.δ n)) atTop (𝓝 0) := by
  intro S H
  have j : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ a ∈ Ioc (0:ℝ) 1, f a δ ∈ S :=
    uniform_ratio fun a w => (h a w).eventually H
  exact (b.thin_right.eventually j).mono fun n u => u _ (b.window n)

theorem sweep_identity {k : Y → ℝ} (j : Integrable k) (m : (∫ u, k u) = 1)
    {F : Y → ℝ} {y : Y} (i : Integrable (fun u => k u * (F (y-u) - F y))) :
    sweep F k y - F y = ∫ u, k u * (F (y-u) - F y) := by
  have l : Integrable (fun u => k u * F (y-u)) :=
    (i.add (j.mul_const (F y))).congr (ae_of_all _ fun u => by
      simp only [Pi.add_apply,mul_sub,sub_add_cancel])
  have e : sweep F k y = ∫ u, k u * F (y-u) := by
    rw [← integral_sub_left_eq_self (fun u => k u * F (y-u)) volume y]
    unfold sweep
    exact integral_congr_ae (ae_of_all _ fun _ => by simp only [sub_sub_cancel,mul_comm])
  simp_rw [mul_sub]
  rw [integral_sub l (j.mul_const _),integral_mul_const,m,one_mul,e]

def averageDiff (G : ℝ → Y → ℝ) (a δ : ℝ) (z : ℝ × Y) :=
  sweep (G z.1) (rectangle (a*δ) δ) z.2 - G z.1 z.2

theorem averages {a : ℝ → ℝ} (h : ∀ δ, a δ ∈ Ioc (0:ℝ) 1)
    (hn : n = 1 ∨ n = 2) (k : IsCompact K) (m : Measurable (Function.uncurry G))
    (u : MemLp (Function.uncurry G) n (volume.restrict (cthickening 1 K))) :
    (∀ᶠ δ in 𝓝[>] (0:ℝ), IntegrableOn (fun z => |averageDiff G (a δ) δ z|^n) K) ∧
    Tendsto (fun δ => ∫ z in K, |averageDiff G (a δ) δ z|^n) (𝓝[>] 0) (𝓝 0) := by
  let J (δ : ℝ) := rectangle (a δ*δ) δ
  let F := Function.uncurry G
  let D (δ : ℝ) (z : ℝ × Y) (v : Y) := J δ v * (F (shift z v) - F z)
  have w := variable_shrinks h
  have md (δ : ℝ) (p : 0 < δ) : Measurable (Function.uncurry (D δ)) :=
    ((w.measurable δ p).comp measurable_snd).mul
      ((m.comp shift_cont.measurable).sub (m.comp measurable_fst))
  have l : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂volume.restrict K, ∀ᵐ v,
      |D δ z v| ≤ J δ v * |F (shift z v) - F z| := by
    filter_upwards [self_mem_nhdsWithin] with δ p
    filter_upwards with z
    filter_upwards with v
    unfold D
    rw [abs_mul,abs_of_nonneg (show 0 ≤ J δ v from w.nonneg _ p _)]
  obtain ⟨b,y⟩ := w.signed hn k.measurableSet m one_pos u md l
  have q : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂volume.restrict K,
      |∫ v, D δ z v|^n = |averageDiff G (a δ) δ z|^n := by
    filter_upwards [b,self_mem_nhdsWithin] with δ i p
    filter_upwards [i.1] with z j
    exact congrArg (fun x : ℝ => |x|^n) (sweep_identity (F:=G z.1) (y:=z.2)
      (w.integrable δ p) (rectangle_integral (mul_pos (h δ).1 p) p) j).symm
  exact ⟨(b.and q).mono fun _ r => Integrable.congr r.1.2 r.2,
    y.congr' (q.mono fun _ v => integral_congr_ae v)⟩

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
