/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAngularLimitMeasure
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompare
public import PlasmaLean.Design.CircularMovingGraphAngleTestUniform

/-! # Kato comparison against nonradial spacetime weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal


open Real AngleTest

private def probeSlice (f : ℝ × Point → ℝ) (x : ℝ × Point) (v : Space) := f (x.1,x.2.1,v)

variable {f : ℝ × Point → ℝ} {K : Set (ℝ × Point)} {L : ℝ}

private theorem joint_curve (c : ContDiff ℝ 2 f) (i : Fin 3) :
    Continuous (fun p : (ℝ × Point) × ℝ =>
      deriv (deriv (curve (probeSlice f p.1) i p.1.2.2)) p.2) := by
  let g := fun x : ℝ × Point => curve (probeSlice f x) i x.2.2
  have a : ContDiff ℝ 2 (Function.uncurry g) := by
    have b := (show ContDiff ℝ 2 (Function.uncurry (AngleTest.orbit i)) from (orbit_smooth i).of_le (by simp)).comp
      (show ContDiff ℝ 2 (fun p : (ℝ × Point) × ℝ => (p.1.2.2,p.2)) by fun_prop)
    exact c.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk b))
  exact (joint_deriv (n:=0) (g:=fun x => deriv (g x)) (joint_deriv (n:=1) a)).continuous

private theorem compact_axis_limit (c : ContDiff ℝ 2 f) (i : Fin 3) (k : IsCompact K)
    (p : 0 < L) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ K, ∀ ν ∈ Icc 0 L,
      |axis (curve (probeSlice f x) i x.2.2) ν h - ν * deriv (deriv (curve (probeSlice f x) i x.2.2)) 0| ≤ ε := by
  have u := (k.prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).uniformContinuousOn_of_continuous
    (joint_curve c i).continuousOn
  obtain ⟨δ,d,j⟩ := uniformContinuousOn_iff.mp u (ε/L) (by positivity)
  have l : Tendsto (fun h : ℝ => √(6*L*h)) (𝓝[>] 0) (𝓝 0) := by
    have b : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (b.const_mul (6*L)).sqrt
  filter_upwards [self_mem_nhdsWithin,l.eventually (gt_mem_nhds (lt_min zero_lt_one d))]
    with h ph lh
  intro x hx ν n
  change 0 < h at ph
  have pn := n.1
  have a : √(6*ν*h) < min 1 δ := lt_of_le_of_lt
    (Real.sqrt_le_sqrt (by gcongr; exact n.2)) lh
  obtain ⟨s,t,b,e,r⟩ := pair (AngleTest.smooth (f:=probeSlice f x) (c.comp (show ContDiff ℝ 2 (fun p : Space => (x.1,x.2.1,p)) by fun_prop)) i x.2.2) pn ph
  have z : angularStep ν h ^ 2 / (6*h) = ν := by
    rw [angularStep,min_eq_right (a.le.trans (min_le_left _ _)),sq_sqrt (by positivity)]
    field_simp
  let D := deriv (deriv (curve (probeSlice f x) i x.2.2))
  have near (y : ℝ) (hy : |y| ≤ angularStep ν h) : |D y-D 0| ≤ ε/L := by
    have m := (hy.trans (min_le_right _ _)).trans_lt a
    have w := j (x,y) ⟨hx,abs_le.mp (m.le.trans (min_le_left _ _))⟩
      (x,0) ⟨hx,by norm_num⟩ (by
        simpa [Prod.dist_eq,Real.dist_eq] using m.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at w
    exact w.le
  rw [r,z,← mul_sub,abs_mul,abs_of_nonneg pn]
  refine (mul_le_mul n.2 ?_ (abs_nonneg _) p.le).trans (mul_div_cancel₀ ε p.ne').le
  change |(D s + D t)/2-D 0| ≤ _
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (near s b)).1,(abs_le.mp (near s b)).2,
    (abs_le.mp (near t e)).1,(abs_le.mp (near t e)).2]

private theorem compact_limit (c : ContDiff ℝ 2 f) (k : IsCompact K) (p : 0 < L)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ K, ∀ ν ∈ Icc 0 L,
      |AngleTest.operator (probeSlice f x) x.2.2 ν h - ν * lap (probeSlice f x) x.2.2| ≤ ε := by
  filter_upwards [eventually_all.mpr (fun i => compact_axis_limit c i k p
    (show 0 < ε/3 by positivity))] with h a
  intro x hx ν n
  rw [axes,lap,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => a i x hx ν n)).trans ?_)
  simp
  linarith


def lapWeight (rate : Fin 6 → ℝ → ℝ) (φ : Weight) : Weight :=
  fun i z => rate i ‖z.2.2‖ * AngleTest.lap (fun p => φ i (z.1,z.2.1,p)) z.2.2

theorem jump_uniform {φ : Weight} {rate : Fin 6 → ℝ → ℝ}
    (c : ∀ i, ContDiff ℝ 2 (φ i)) (k : IsCompact K)
    (b : ∀ i, ∃ A : ℝ, ∀ x ∈ K, rate i ‖x.2.2‖ ∈ Icc 0 A)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ x ∈ K,
      |jumpWeight rate δ φ i x - lapWeight rate φ i x| ≤ ε := by
  rw [eventually_all]
  intro i
  obtain ⟨A,a⟩ := b i
  filter_upwards [compact_limit (c i) k (lt_of_lt_of_le zero_lt_one (le_max_left 1 A)) pe]
    with δ h
  intro x hx
  exact h x hx _ ⟨(a x hx).1,(a x hx).2.trans (le_max_right _ _)⟩

/-- Uniform convergence for the physical singular angular laws on a fixed
compact spacetime and momentum region separated from zero momentum. -/
theorem jump_annulus {φ : Weight} {rate : Fin 6 → ℝ → ℝ}
    (c : ∀ i, ContDiff ℝ 2 (φ i)) (k : IsCompact K)
    (b : Sample.Singular L rate) {r : ℝ} (pr : 0 < r)
    (ann : ∀ x ∈ K, ‖x.2.2‖ ∈ Icc r L)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ x ∈ K,
      |jumpWeight rate δ φ i x - lapWeight rate φ i x| ≤ ε := by
  refine jump_uniform c k ?_ pe
  intro i
  obtain ⟨M,_,m⟩ := b i
  refine ⟨|M|/r^3,?_⟩
  intro x hx
  obtain ⟨a,d⟩ := ann x hx
  have p := pr.trans_le a
  obtain ⟨s,t⟩ := m x.2.2 (mem_ball_zero_iff.mpr (by linarith)) (norm_pos_iff.mp p)
  exact ⟨s,t.trans ((div_le_div_of_nonneg_right (le_abs_self M) (by positivity)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by gcongr)))⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
