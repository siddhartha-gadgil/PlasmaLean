/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupForcedCone

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

abbrev Window (S : ℝ) := ↥(Icc (0:ℝ) S)
abbrev History (S : ℝ) := C(Window S, State)

variable {S : ℝ}

/-- Nonanticipating solver for the current on a finite interval. -/
def Causal (A : History S → History S) : Prop :=
  ∀ t : Window S, ∀ u v : History S, (∀ r : Window S, r.val ≤ t.val → u r = v r) →
    A u t = A v t

def lag (δ : ℝ) (p : 0 ≤ δ) : C(Window S, Window S) :=
  ⟨fun t => ⟨max 0 (t.val-δ),le_max_left _ _,max_le
    (t.property.1.trans t.property.2) ((sub_le_self _ p).trans t.property.2)⟩,by fun_prop⟩

theorem lag_bound (δ : ℝ) (p : 0 ≤ δ) (t : Window S) :
    dist (lag δ p t) t ≤ δ := by
  change dist (max 0 (t.val-δ)) t.val ≤ _
  rw [Real.dist_eq,abs_le]
  constructor
  · linarith [le_max_right (0:ℝ) (t.val-δ)]
  · linarith [max_le t.property.1 (sub_le_self t.val p)]

theorem delayed {A : History S → History S} (ca : Causal A)
    (init : ∀ u v : History S, ∀ t : Window S, t.val = 0 → A u t = A v t)
    {δ : ℝ} (p : 0 < δ) :
    ∃ x, x = (A x).comp (lag δ p.le) := by
  let D (x : History S) := (A x).comp (lag δ p.le)
  have h (n : ℕ) : ∃ x, ∀ t : Window S, t.val ≤ n*δ → x t = D x t := by
    induction n with
    | zero =>
      refine ⟨D 0,fun t ht => ?_⟩
      apply init 0 (D 0) (lag δ p.le t)
      change max 0 (t.val-δ) = 0
      simp only [Nat.cast_zero,zero_mul] at ht
      exact max_eq_left (by linarith)
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      refine ⟨D x,fun t ht => ca (lag δ p.le t) x (D x) fun r hr => hx r (hr.trans ?_)⟩
      change max 0 (t.val-δ) ≤ n*δ
      rw [Nat.cast_succ] at ht
      exact max_le (by positivity) (by linarith)
  obtain ⟨n,b⟩ := exists_nat_gt (S/δ)
  obtain ⟨x,hx⟩ := h n
  exact ⟨x,ContinuousMap.ext fun t => hx t (t.property.2.trans ((div_lt_iff₀ p).mp b).le)⟩

theorem causal_fixed {A : History S → History S} (ca : Causal A)
    (init : ∀ u v : History S, ∀ t : Window S, t.val = 0 → A u t = A v t)
    (c : Continuous A) {K : Set (History S)} (cp : IsCompact K)
    (ran : ∀ x, A x ∈ K) : ∃ x, A x = x := by
  let d (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have p (n : ℕ) : 0 < d n := by unfold d; positivity
  choose x hx using fun n => delayed ca init (p n)
  obtain ⟨y,_,φ,b,h⟩ := cp.tendsto_subseq (fun n => ran (x n))
  have j : Tendsto (x ∘ φ) atTop (𝓝 y) := by
    rw [Metric.tendsto_nhds]
    intro ε pe
    obtain ⟨δ,q,e⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous y.continuous) (ε/3) (by positivity)
    have l : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [h.eventually (Metric.ball_mem_nhds y (show 0 < ε/3 by positivity)),
      (l.comp b.tendsto_atTop).eventually (gt_mem_nhds q)] with n m r
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ ε/3+ε/3 by positivity)).mpr ?_)
      (by linarith)
    intro t
    change dist (x (φ n) t) (y t) ≤ _
    rw [hx (φ n),ContinuousMap.comp_apply]
    refine (dist_triangle _ (y (lag _ (p (φ n)).le t)) _).trans (add_le_add ?_ ?_)
    · exact (ContinuousMap.dist_apply_le_dist _).trans (Metric.mem_ball.mp m).le
    · exact (e ((lag_bound _ _ _).trans_lt r)).le
  exact ⟨y,tendsto_nhds_unique ((c.tendsto y).comp j) h⟩

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
