/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateBound

/-! # Smoothed launch and the exact two-trace initial profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction

variable {q : Fin 6 → ℝ} {l r : Seed q} {Z M P a b : ℝ}

def seedProfile (l r : Seed q) (Z : ℝ) (i : Fin 6) (x : Y) :=
  if |x.1| ≤ Z then if x.1 < 0 then l.val (i,x.2) else r.val (i,x.2) else 0

theorem seedProfile_meas (l r : Seed q) (Z : ℝ) (i : Fin 6) :
    Measurable (seedProfile l r Z i) := by
  have a : Measurable (fun x : Y => (i,x.2)) := measurable_const.prodMk measurable_snd
  exact Measurable.ite (measurableSet_le continuous_fst.abs.measurable measurable_const)
    (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      (l.cont.measurable.comp a) (r.cont.measurable.comp a)) measurable_const

theorem seedProfile_ae (l r : Seed q) (Z : ℝ) (i : Fin 6) (x : ℝ) :
    ∀ᵐ p, lineLaunch l r Z x (i,p) = seedProfile l r Z i (x,p) := by
  have z : ∀ᵐ y ∂μ, (0 : Cell) y = 0 := Lp.coeFn_zero ℝ 1 μ
  filter_upwards [species_ae (seedCell_ae l) i,species_ae (seedCell_ae r) i,species_ae z i]
    with p u v w
  simp only [lineLaunch,seedProfile]
  split_ifs <;> assumption

theorem seedProfile_bounds (lm : ∀ y, l.val y ≤ M) (rm : ∀ y, r.val y ≤ M)
    (Z : ℝ) (i : Fin 6) (x : Y) : seedProfile l r Z i x ∈ Icc 0 M := by
  unfold seedProfile
  split_ifs
  · exact ⟨l.nonneg _,lm _⟩
  · exact ⟨r.nonneg _,rm _⟩
  exact ⟨le_rfl,(l.nonneg _).trans (lm (i,x.2))⟩

theorem seedProfile_bound (lm : ∀ y, l.val y ≤ M) (rm : ∀ y, r.val y ≤ M)
    (Z : ℝ) (i : Fin 6) (x : Y) : ‖seedProfile l r Z i x‖ ≤ M := by
  obtain ⟨h,k⟩ := seedProfile_bounds lm rm Z i x
  exact (Real.norm_of_nonneg h).le.trans k

theorem seedProfile_uniform (l r : Seed q) :
    ∃ M, (∀ y, l.val y ≤ M) ∧ (∀ y, r.val y ≤ M) := by
  obtain ⟨U,u⟩ := l.cont.bounded_above_of_compact_support l.compact
  obtain ⟨V,v⟩ := r.cont.bounded_above_of_compact_support r.compact
  exact ⟨max U V,fun y => le_max_of_le_left ((le_abs_self _).trans (u y)),
    fun y => le_max_of_le_right ((le_abs_self _).trans (v y))⟩

theorem seedProfile_local (l r : Seed q) (Z : ℝ) (i : Fin 6) :
    LocallyIntegrable (seedProfile l r Z i) volume := by
  obtain ⟨M,u,v⟩ := seedProfile_uniform l r
  intro y
  refine ⟨closedBall y 1,closedBall_mem_nhds _ zero_lt_one,?_⟩
  exact IntegrableOn.of_bound measure_closedBall_lt_top
    (seedProfile_meas l r Z i).aestronglyMeasurable M
    (ae_of_all _ (seedProfile_bound u v Z i))

theorem seed_start (l r : Seed q) (Z : ℝ) (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (x : Y) :
    start (lineLaunch l r Z) (place i (atCenter b x.2)) (atCenter a x.1) =
      sweep (seedProfile l r Z i) (rectangle a b) x := by
  have m := sweep_int (seedProfile_local l r Z i) (rectangle_smooth a b).continuous
    (rectangle_compact pa pb) x
  unfold start sweep
  refine Eq.trans ?_ (integral_prod _ m).symm
  apply integral_congr_ae
  filter_upwards with t
  rw [test_place,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [seedProfile_ae l r Z i t] with p h
  simp only [h,atCenter,rectangle,Prod.fst_sub,Prod.snd_sub]
  ring

theorem seed_start_bound (lm : ∀ y, l.val y ≤ M) (rm : ∀ y, r.val y ≤ M)
    (Z : ℝ) (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (x : Y) :
    ‖start (lineLaunch l r Z) (place i (atCenter b x.2)) (atCenter a x.1)‖ ≤ M := by
  rw [seed_start l r Z i pa pb]
  exact sweep_bound (ae_of_all _ (seedProfile_bound lm rm Z i)) pa pb x

theorem seed_controlled (u : Fits l M P) (v : Fits r M P) (Z : ℝ) (i : Fin 6)
    (pa : 0 < a) (pb : 0 < b) (x : Y) :
    ‖seedProfile l r Z i x‖ ≤ M ∧
    ‖start (lineLaunch l r Z) (place i (atCenter b x.2)) (atCenter a x.1)‖ ≤ M :=
  ⟨seedProfile_bound (fun y => (u y).1) (fun y => (v y).1) Z i x,
    seed_start_bound (fun y => (u y).1) (fun y => (v y).1) Z i pa pb x⟩

theorem ScalePath.initial (s : ScalePath) (l r : Seed q) (Z : ℝ) (i : Fin 6)
    {n : ℕ} {A : Set Y} (k : IsCompact A) (hn : n = 1 ∨ n = 2) :
    Tendsto (fun j => ∫ x in A,
      |start (lineLaunch l r Z) (place i (atCenter (s.δ j) x.2))
        (atCenter (s.a j * s.δ j) x.1) - seedProfile l r Z i x|^n) atTop (𝓝 0) := by
  obtain ⟨M,u,v⟩ := seedProfile_uniform l r
  apply (s.static k hn (seedProfile_meas l r Z i)
    (ae_of_all _ (seedProfile_bound u v Z i))).congr
  intro j
  apply integral_congr_ae
  filter_upwards with x
  rw [seed_start l r Z i (mul_pos (s.window j).1 (s.positive j)) (s.positive j)]
  rfl

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
