/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleDisk
public import PlasmaLean.Design.CircularCoilJet
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Spatial differentiation under a compact disk integral -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Metric
open scoped ContDiff

variable {ρ : ℝ} {g : DiskPoint → Space → Space}

private theorem disk_slice {p : DiskPoint × Space} {n : ℕ}
    (h : ContDiffAt ℝ (n : ℕ∞ω) (Function.uncurry g) p)
    (i m : ℕ) (hi : m + i ≤ n) :
    ContDiffAt ℝ (m : ℕ∞ω) (fun q : DiskPoint × Space => iteratedFDeriv ℝ i (g q.1) q.2) p := by
  induction i generalizing m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ Space Space).symm.contDiff.contDiffAt.comp p
      (h.of_le (by exact_mod_cast (show m ≤ n by omega)))
  | succ i ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    apply (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => Space)
      Space).symm.contDiff.contDiffAt.comp p
    apply ContDiffAt.fderiv (f := fun q : DiskPoint × Space => iteratedFDeriv ℝ i (g q.1))
      (g := Prod.snd) (n := ((m+1 : ℕ) : ℕ∞ω)) _ contDiffAt_snd (by simp)
    exact (ih (m+1) (by omega)).comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

private theorem disk_taylor {x : Space} {n : ℕ} {r : ℝ}
    (smooth : ∀ p ∈ closedBall (0 : DiskPoint) ρ, ∀ y ∈ closedBall x r,
      ContDiffAt ℝ (n : ℕ∞ω) (Function.uncurry g) (p,y)) :
    HasFTaylorSeriesUpToOn (n : ℕ∞ω)
      (fun y => ∫ p in closedBall (0 : DiskPoint) ρ, g p y)
      (fun y i => ∫ p in closedBall (0 : DiskPoint) ρ, ftaylorSeries ℝ (g p) y i)
      (ball x r) := by
  let D := closedBall (0 : DiskPoint) ρ
  have cp : IsCompact D := isCompact_closedBall _ _
  let P := fun y p => ftaylorSeries ℝ (g p) y
  have cont (i : ℕ) (hi : (i : ℕ∞ω) ≤ n) :
      ContinuousOn (fun q : DiskPoint × Space => P q.2 q.1 i) (D ×ˢ closedBall x r) := by
    rintro ⟨p,y⟩ ⟨hp,hy⟩
    have le : i ≤ n := by exact_mod_cast hi
    exact (disk_slice (smooth p hp y hy) i 0 (by omega)).continuousAt.continuousWithinAt
  have bounds (i : ℕ) : ∃ C : ℝ, (i : ℕ∞ω) ≤ n →
      ∀ q ∈ D ×ˢ closedBall x r, ‖P q.2 q.1 i‖ ≤ C := by
    by_cases le : (i : ℕ∞ω) ≤ n
    · obtain ⟨C,hC⟩ := (cp.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn (cont i le)
      exact ⟨C,fun _ => hC⟩
    exact ⟨0,fun h' => (le h').elim⟩
  choose C hC using bounds
  have ts : HasFTaylorSeriesUpToOn (n : ℕ∞ω)
      (fun y => ∫ p in D, g p y) (fun y i => ∫ p in D, P y p i) (ball x r) := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (F := fun y p => g p y)
      (p := P) (bound := fun i _ => C i) isOpen_ball
    · intro y hy i hi
      exact ((cont i hi).comp (continuousOn_id.prodMk continuousOn_const)
        (fun p hp => ⟨hp,ball_subset_closedBall hy⟩)).aestronglyMeasurable measurableSet_closedBall
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
      exact fun y hy i hi => hC i hi (p,y) ⟨hp,ball_subset_closedBall hy⟩
    · intro i _
      exact integrableOn_const cp.measure_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
      have cd : ContDiffOn ℝ (n : ℕ∞ω) (g p) (ball x r) :=
        fun y hy => ((smooth p hp y (ball_subset_closedBall hy)).comp y
          (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
      exact (cd.ftaylorSeriesWithin isOpen_ball.uniqueDiffOn).congr_series
        (fun i _ => iteratedFDerivWithin_of_isOpen i isOpen_ball)
  exact ts

theorem disk_integral {x : Space}
    (h : ∀ p ∈ closedBall (0 : DiskPoint) ρ, ContDiffAt ℝ ∞ (Function.uncurry g) (p,x))
    (n : ℕ) :
    ContDiffAt ℝ (n : ℕ∞ω) (fun y => ∫ p in closedBall (0 : DiskPoint) ρ, g p y) x ∧
    iteratedFDeriv ℝ n (fun y => ∫ p in closedBall (0 : DiskPoint) ρ, g p y) x =
      ∫ p in closedBall (0 : DiskPoint) ρ, iteratedFDeriv ℝ n (g p) x := by
  let D := closedBall (0 : DiskPoint) ρ
  have cp : IsCompact D := isCompact_closedBall _ _
  let S := {q | ContDiffAt ℝ (n : ℕ∞ω) (Function.uncurry g) q}
  have sub : D ×ˢ {x} ⊆ interior S := by
    rintro ⟨p,y⟩ ⟨hp,hy⟩
    have e : y = x := mem_singleton_iff.mp hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr
      (((contDiffAt_infty.mp (h p hp)) n).eventually (by simp))
  obtain ⟨U,V,_,ov,du,xv,inc⟩ :=
    generalized_tube_lemma cp isCompact_singleton isOpen_interior sub
  obtain ⟨r,pr,br⟩ := (nhds_basis_closedBall (x := x)).mem_iff.mp (ov.mem_nhds (xv (mem_singleton x)))
  have smooth (p) (hp : p ∈ D) (y) (hy : y ∈ closedBall x r) :
      ContDiffAt ℝ (n : ℕ∞ω) (Function.uncurry g) (p,y) :=
    show (p,y) ∈ S from interior_subset (inc (show (p,y) ∈ U ×ˢ V from ⟨du hp,br hy⟩))
  have ts := disk_taylor (g := g) (ρ := ρ) (x := x) (r := r) (n := n) smooth
  have hx := mem_ball_self (x := x) pr
  have eq := ts.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) le_rfl isOpen_ball.uniqueDiffOn hx
  constructor
  rotate_left
  · rw [← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := fun y => ∫ p in D, g p y) n isOpen_ball hx]
    exact eq.symm
  have ts' : HasFTaylorSeriesUpToOn ((n : ℕ∞) : ℕ∞ω)
      (fun y => ∫ p in D, g p y) (fun y i => ∫ p in D, ftaylorSeries ℝ (g p) y i) (ball x r) := by
    simpa using ts
  simpa using ts'.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx)

end PlasmaLean.Circular.CoilControl
