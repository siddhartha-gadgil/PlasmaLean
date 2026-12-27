/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateJoint
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateAverages

/-! # Strong recovery of densities and sources on each compact phase region -/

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

namespace ScalePath

variable (b : ScalePath) {A : Set Y} {n : ℕ} {G : ℝ → Y → ℝ}

theorem local_average {K : Set (ℝ × Y)} (k : IsCompact K)
    (hn : n = 1 ∨ n = 2) (m : Measurable (Function.uncurry G))
    (u : MemLp (Function.uncurry G) n (volume.restrict (cthickening 1 K))) :
    (∀ᶠ j in atTop, IntegrableOn (fun z : ℝ × Y =>
      |sweep (G z.1) (b.k j) z.2 - G z.1 z.2|^n) K) ∧
    Tendsto (fun j => ∫ z in K, |sweep (G z.1) (b.k j) z.2 - G z.1 z.2|^n) atTop (𝓝 0) := by
  have q : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ a ∈ Ioc (0:ℝ) 1,
      IntegrableOn (fun z => |averageDiff G a δ z|^n) K :=
    uniform_ratio fun _ h => (averages h hn k m u).1
  exact ⟨(b.thin_right.eventually q).mono fun j w => w _ (b.window j),
    b.of_ratio (f:=fun a δ => ∫ z in K, |averageDiff G a δ z|^n)
      (fun _ h => (averages h hn k m u).2)⟩

/-- Strong local recovery on a time slab for any bounded measurable
input. The exceptional set in the slab bound may include entire time
slices. The aspect ratios and scales need no regularity or monotonicity. -/
theorem recover (k : IsCompact A) (hn : n = 1 ∨ n = 2)
    (m : Measurable (Function.uncurry G)) {N : ℝ}
    (u : ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Y), |G z.1 z.2| ≤ N) :
    (∀ᶠ j in atTop, IntegrableOn (fun z : ℝ × Y =>
      |sweep (G z.1) (b.k j) z.2 - G z.1 z.2|^n) (Ioc 0 T ×ˢ A)) ∧
    Tendsto (fun j => ∫ t in Ioc 0 T, ∫ y in A,
      |sweep (G t) (b.k j) y - G t y|^n) atTop (𝓝 0) := by
  let K := Icc (0:ℝ) T ×ˢ A
  have c : IsCompact K := isCompact_Icc.prod k
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume))] at u
  obtain ⟨g,mg,l,v⟩ := time_collar measurableSet_Icc m u
  let B : ℝ → Y → ℝ := Function.curry g
  have h : Measurable (Function.uncurry B) := mg
  obtain ⟨o,t⟩ := b.local_average c hn h (v K c 1 n)
  let D := fun (q : ℝ → Y → ℝ) (j : ℕ) (z : ℝ × Y) =>
    |sweep (q z.1) (b.k j) z.2 - q z.1 z.2|^n
  have e (j : ℕ) : EqOn (D B j) (D G j) K := by
    intro z hz
    have f : B z.1 = G z.1 := funext (fun y => l (z.1,y) hz.1)
    simp only [D,f]
  have w : ∀ᶠ j in atTop, IntegrableOn (D G j) K :=
    o.mono fun j a => a.congr_fun (e j) c.measurableSet
  refine ⟨w.mono fun _ a => a.mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl),?_⟩
  apply t.congr'
  filter_upwards [w] with j r
  exact (setIntegral_congr_fun c.measurableSet (e j)).trans
    ((setIntegral_prod (D G j) r).trans integral_Icc_eq_integral_Ioc)

variable (r : Realization T e M P D Z L d par angle H l r₀)

theorem phase (i : Fin 6) (k : IsCompact A) (hn : n = 1 ∨ n = 2) :
    Tendsto (fun j => ∫ t in Ioc 0 T, ∫ y in A,
      |sweep (speciesPhase r i t) (b.k j) y - speciesPhase r i t y|^n) atTop (𝓝 0) :=
  (b.recover k hn (species_meas r i) (N:=r.C)
    (ae_of_all _ fun z => by rw [← Real.norm_eq_abs]; exact species_bound r i z.1 z.2)).2

theorem source {Q g : Fin 6 → ℝ × ℝ → Space → ℝ}
    (src : SourceRep T L d par g Q) (i : Fin 6) (k : IsCompact A) (hn : n = 1 ∨ n = 2) :
    Tendsto (fun j => ∫ t in Ioc 0 T, ∫ y in A,
      |sweep (slice (Q i) t) (b.k j) y - slice (Q i) t y|^n) atTop (𝓝 0) := by
  obtain ⟨N,_,q⟩ := src.bound
  exact (b.recover k hn (slice_meas (src.meas i)) (N:=N)
    (ae_of_all _ fun z => by rw [← Real.norm_eq_abs]; exact q i _ _)).2

end ScalePath

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
