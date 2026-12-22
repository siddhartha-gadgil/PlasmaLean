/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPeriod
public import PlasmaLean.Design.CircularGapPencil

/-! # Identifying periods of two real slices by convexity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric



namespace Domain

variable {H V : Ham} {m M : ℝ} (U : Domain H V m M)

def HasPeriod (freq b : ℝ) : Prop :=
  ∃ X : TiltGraph H V (1/2) 2 freq b, ∀ z, (z,X.mom z) ∈ U.S

theorem comparison {f g a b : ℝ} {X : TiltGraph H V (1/2) 2 f a}
    {Y : TiltGraph H V (1/2) 2 g b} (hx : ∀ z, (z,X.mom z) ∈ U.S)
    (hy : ∀ z, (z,Y.mom z) ∈ U.S) : TiltGraph.Curvature X Y m M :=
  ⟨fun z p hp => U.diff z p (U.segment z _ _ (hx z) (hy z) p hp),
    fun z p hp => U.curv z p (U.segment z _ _ (hx z) (hy z) p hp)⟩

theorem unique_period (hm : 0 < m) (hM : 0 < M)
    {f a b : ℝ} (x : U.HasPeriod f a) (y : U.HasPeriod f b) : a = b := by
  obtain ⟨X,hx⟩ := x
  obtain ⟨Y,hy⟩ := y
  have h := (X.quadratic Y (by norm_num) hm hM (U.comparison (X := X) (Y := Y) hx hy)).1
  rw [sub_self,mul_zero] at h
  by_contra ne
  exact (not_lt_of_ge h) (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne))))

end Domain

def Setup.SliceAt {q : Plan} (u : Setup q) (freq t b : ℝ) :=
  (t:ℂ) ∈ ball (0:ℂ) q.ρ ∧ slice (u.seed t).X = Prod.fst ∧
    ∃ (H V : Ham) (m M : ℝ) (U : Domain H V m M),
      0 < m ∧ 0 < M ∧ u.Compatible t U ∧ U.HasPeriod freq b

theorem Setup.Sequence.slice_period {q : Plan} {u : Setup q} {freq t b : ℝ}
    {w : Allowed q freq} {G : ℕ → Lift} (h : u.Sequence w G) (s : u.SliceAt freq t b)
    {v : ℂ} (lim : Tendsto (fun i => (G i t).b) atTop (𝓝 v)) : v.re = b := by
  obtain ⟨ht,init,H,V,m,M,U,pm,pM,c,pr⟩ := s
  obtain ⟨g,ran,_⟩ := h.analytic_graph strip_analytic init ht c
    (Complex.continuous_re.continuousAt.tendsto.comp lim)
  exact U.unique_period pm pM ⟨g,ran⟩ pr

end PlasmaLean.Circular.CoilControl.Newton
