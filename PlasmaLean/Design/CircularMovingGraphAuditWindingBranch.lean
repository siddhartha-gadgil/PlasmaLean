/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingRestriction

/-! # A pressure branch for one retained slope over the common disk -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {g : MetricData} {κ γ : ℝ} {a : Surface g κ} {q : Plan} {u : Setup q}
  {s L E x d m M r : ℝ} {t : ℝ} {J : Lift} {A : Angular}

structure Branch (a : Surface g κ) (x ρ s r C : ℝ) (J : Lift) (A : ℂ → Angular) : Prop where
  base : x = κ → J 0 = a.l
  complex : ∀ t ∈ ball (0:ℂ) ρ, Solution a.f t x s (J t) (A t)
  parameter : Holomorphic J ρ s
  jets : Uniform J ρ (s/2/2) C
  physical : ∀ t : ℝ, |t| < ρ → ∃ G, Realized g t x r (J t) (A t) G

variable {δ b ρ C : ℝ}

theorem build (p : Prepared a γ u d m M r) (h : Setup.LinearWindow q δ)
    (pb : 0 < b) (cap : b ≤ 1) (tiny : b*(q.r/2)/2 < (q.s/2)/8)
    (pρ : 0 < ρ) (time : ρ ≤ d) (disc : ρ ≤ b*δ)
    (hx : x ∈ patch κ (2*γ) 1) (small : |x-κ| ≤ b*q.e/2)
    (v : ∀ l : Labels, Close l a.l (q.s/2) q.L (b*(q.r/2)) x → Shifts l (q.s/2) →
      Values l (q.s/2/2) C) :
    ∃ J A, Branch a x (ρ/2) (q.s/2) r (price ρ (q.s/2/2) C) J A := by
  obtain ⟨w,f⟩ := p.fixed x hx
  have y : |x-u.a| ≤ b*q.e/2 := by rwa [p.slope]
  obtain ⟨Z,i⟩ := Setup.scaled_iteration h pb cap w f y
  let J := limit Z
  have l : ball (0:ℂ) ρ ⊆ ball 0 (b*δ) := ball_subset_ball disc
  have k : ball (0:ℂ) (ρ/2) ⊆ ball 0 ρ := ball_subset_ball (half_le_self pρ.le)
  have j : Holomorphic J ρ (q.s/2) :=
    ⟨fun _ z => (analytic i z).2.1.mono l,fun _ z => (analytic i z).2.2.mono l,
      (periods_analytic i).1.mono l,(periods_analytic i).2.mono l⟩
  have c (t : ℂ) (ht : t ∈ ball (0:ℂ) ρ) :
      Close (J t) a.l (q.s/2) q.L (b*(q.r/2)) x := by
    rw [← p.initial t]
    exact close i (q.scaled_total b pb cap) (l ht)
  have b' : b*(q.r/2) ≤ 1/2 := (mul_le_of_le_one_left (half_pos q.hr).le cap).trans
    ((half_le_self q.hr.le).trans q.cap)
  have s (t : ℂ) (ht : t ∈ ball (0:ℂ) (b*δ)) : Shifts (J t) (q.s/2) := by
    have b := shifts i ht
    exact b
  have jets := uniform pρ (positive q) j (C := C) (fun t ht =>
    ⟨(c t ht).x,(c t ht).y,v _ (c t ht) (s _ (l ht))⟩)
  have sol (t : ℂ) (ht : t ∈ ball (0:ℂ) (ρ/2)) :
      ∃ A, Solution a.f t x (q.s/2) (J t) A := by
    have a' := l (k ht)
    refine solve (positive q) a.id (c t (k ht)) (s _ a') tiny b'
      (real i a') (fun _ m => jacobian i a' m) ?_ ?_
    · intro z m
      rw [← p.ham,← p.speed]
      exact solved (u := u.scaledSetup h pb cap) i a' m
    · intro z m
      have e : b*δ ≤ q.ρ := (h.le cap).trans (half_le_self q.disc.le)
      exact p.good _ _ _ ⟨ball_subset_ball e a',smaller (half_le_self (by
        linarith [positive q])) m,near (u := u.scaledSetup h pb cap) i a' m⟩
  choose! A ok using sol
  refine ⟨J,A,?_,ok,⟨fun z e => (j.x z e).mono k,fun z e => (j.w z e).mono k,
    j.b.mono k,j.c.mono k⟩,jets,?_⟩
  · intro e
    exact (fixed i (e.trans p.slope.symm)).trans (p.initial 0)
  intro t ht
  have e : (t:ℂ) ∈ ball (0:ℂ) (ρ/2) := by simpa [mem_ball] using ht
  obtain ⟨U,rU,y⟩ := p.domain t ((ht.trans_le (half_le_self pρ.le)).trans_le time)
  apply restrict i (l (k e)) (ok _ e) a.reg p.radius _ rU y
  change slice (u.seed t).X = _
  rw [p.initial,a.id]
  funext z
  simp [slice]

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
