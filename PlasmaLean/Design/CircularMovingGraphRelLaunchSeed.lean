/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildEvolution
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesWeakGauss

/-! # Two-cell launch for the six-species kinetic evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology Metric Mild
open scoped ENNReal

structure Seed (q : Fin 6 → ℝ) where
  val : Momentum → ℝ
  cont : Continuous val
  compact : HasCompactSupport val
  nonneg : ∀ y, 0 ≤ val y
  neutral : (∫ y, val y * q y.1 ∂μ) = 0

namespace Seed
variable {q : Fin 6 → ℝ} (u v : Seed q) (A O : Set Space)

def piece (z : Phase) : ℝ := by
  classical
  exact if z.1 ∈ A then u.val z.2 else if z.1 ∈ O then v.val z.2 else 0

theorem eq_inner (x : Space) (hx : x ∈ A) (y : Momentum) :
    piece u v A O (x,y) = u.val y := by simp [piece,hx]

theorem eq_outer (x : Space) (hx : x ∈ O \ A) (y : Momentum) :
    piece u v A O (x,y) = v.val y := by simp [piece,hx.1,hx.2]

theorem eq_vacant (x : Space) (hx : x ∉ O) (i : A ⊆ O) (y : Momentum) :
    piece u v A O (x,y) = 0 := by simp [piece,hx,mt (@i x) hx]

theorem limits : ∃ M P : ℝ, 0 < M ∧ 0 < P ∧ ∀ z : Phase,
    piece u v A O z ∈ Icc 0 M ∧ (z.2.2 ∉ closedBall 0 P → piece u v A O z = 0) := by
  obtain ⟨m,b⟩ := u.compact.exists_bound_of_continuous u.cont
  obtain ⟨n,c⟩ := v.compact.exists_bound_of_continuous v.cont
  obtain ⟨P,p,h⟩ := (((u.compact.union v.compact).image
    (continuous_snd : Continuous (Prod.snd : Momentum → Space))).isBounded).subset_closedBall_lt 0 0
  refine ⟨max (max m n) 1,P,lt_of_lt_of_le zero_lt_one (le_max_right _ _),p,fun z => ?_⟩
  unfold piece
  split
  · exact ⟨⟨u.nonneg _,(le_abs_self _).trans ((b _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))⟩,
      fun hn => Classical.byContradiction fun ne => hn (h ⟨z.2,Or.inl (subset_tsupport _ ne),rfl⟩)⟩
  split
  · exact ⟨⟨v.nonneg _,(le_abs_self _).trans ((c _).trans
      ((le_max_right _ _).trans (le_max_left _ _)))⟩,
      fun hn => Classical.byContradiction fun ne => hn (h ⟨z.2,Or.inr (subset_tsupport _ ne),rfl⟩)⟩
  exact ⟨⟨le_rfl,zero_le_one.trans (le_max_right _ _)⟩,fun _ => rfl⟩

theorem launch (ma : MeasurableSet A) (mo : MeasurableSet O) (i : A ⊆ O)
    (bo : Bornology.IsBounded O) :
    ∃ w : Total, (⇑w =ᵐ[ν] piece u v A O) ∧ MemLp (⇑w) 2 ν ∧
      (∀ᵐ x, density q w x = 0) ∧ ∃ M P R : ℝ, 0 < M ∧ 0 < P ∧ 0 < R ∧
        Box M w ∧ (∀ᵐ z ∂ν, z.1 ∉ closedBall 0 R → w z = 0) ∧
        (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → w z = 0) := by
  classical
  obtain ⟨M,P,pm,pp,b⟩ := limits u v A O
  obtain ⟨R,pr,r⟩ := bo.subset_closedBall_lt 0 0
  let K := closedBall (0:Space) R ×ˢ ((univ : Set (Fin 6)) ×ˢ closedBall (0:Space) P)
  have cp : IsCompact K := (isCompact_closedBall _ _).prod
    (isCompact_univ.prod (isCompact_closedBall _ _))
  have me : Measurable (piece u v A O) :=
    Measurable.ite (measurable_fst ma) (u.cont.measurable.comp measurable_snd)
      (Measurable.ite (measurable_fst mo) (v.cont.measurable.comp measurable_snd) measurable_const)
  have out (z : Phase) (h : z.1 ∉ closedBall 0 R) : piece u v A O z = 0 :=
    eq_vacant u v A O z.1 (mt (@r _) h) i z.2
  have mem (p : ℝ≥0∞) : MemLp (piece u v A O) p ν := by
    have h : MemLp (K.indicator fun _ => M) p ν := by
      have : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.mpr cp.measure_lt_top.ne
      exact (memLp_indicator_iff_restrict cp.measurableSet.nullMeasurableSet).mpr (memLp_const _)
    apply h.mono' me.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (b z).1.1]
    by_cases s : z ∈ K
    · rw [indicator_of_mem s]; exact (b z).1.2
    rw [indicator_of_notMem s]
    by_cases j : z.1 ∈ closedBall 0 R
    · exact ((b z).2 (fun hz => s ⟨j,mem_univ _,hz⟩)).le
    exact (out _ j).le
  let w := (mem 1).toLp _
  have e : ⇑w =ᵐ[ν] piece u v A O := (mem 1).coeFn_toLp
  refine ⟨w,e,(mem 2).ae_eq e.symm,?_,M,P,R,pm,pp,pr,?_,?_,?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod e] with x hx
    unfold density
    rw [integral_congr_ae (hx.mono (fun y h => congrArg (fun r => r * q y.1) h))]
    by_cases a : x ∈ A
    · simpa only [piece,a,ite_true] using u.neutral
    by_cases o : x ∈ O
    · simpa only [piece,a,o,ite_true,ite_false] using v.neutral
    simp [piece,a,o]
  · exact e.mono fun z h => h.symm ▸ (b z).1
  · exact e.mono fun z h j => h.trans (out z j)
  · exact e.mono fun z h j => h.trans ((b z).2 j)
