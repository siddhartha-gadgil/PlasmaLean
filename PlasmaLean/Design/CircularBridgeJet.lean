/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBridgeFamily

/-! # The interpolated derivative bounds from a common disc -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace PeriodFamily
variable {a γ R : ℝ} {F : ℝ → ℂ → ℂ} (p : PeriodFamily a γ R F)
  (d : Bridge a γ R)

include p d in
theorem jet (ma : a ∈ retained (γ/2) 3) {k : ℕ} {K c : ℝ}
    (pk : 0 < K) (pc : 0 < c)
    (central : ∀ᶠ t : ℝ in 𝓝[>] 0, |realJet F 0 a t| ≤ K*t^(k+1))
    (seed : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ Ioc (h/2) h,
      2*c*h^k ≤ |deriv (realJet F 0 a) t|) :
    ∃ j : DropJet a (d.extend (realJet F 0)), j.r = d.r := by
  obtain ⟨B,bd⟩ := disc_deriv (M := p.M) p.pos (k+1+1)
  have ha : a ∈ Icc (a-d.r) (a+d.r) := by simp [d.pos.le]
  have orig : a ∈ patch a γ R := ⟨ma,by simp [p.radius.le]⟩
  have ord := p.slope.mono fun t h => d.order (b := realJet F 0) (t := t) h
  have pos : 0 < p.ρ/4 := by linarith [p.pos]
  refine ⟨{
    r := d.r
    l := p.l
    K := K
    L := p.L
    c := c
    k := k
    radius := d.pos
    lower := p.lower
    upper := p.upper
    size := pk
    trans := pc
    central := by rw [d.fixed _ ha ma]; exact central
    cont := ord.mono fun _ h => h.cont p.lower p.upper
    order := ord.mono fun _ h x hx y hy le => (h x hx y hy le).1
    lip := ord.mono fun _ h => h.lip p.lower
    J := fun i => d.extend (realJet F i)
    init := rfl
    ρ := p.ρ/4
    pos := pos
    M := B
    diff := fun _ hx i _ _ ht => d.diff hx (fun _ hy => p.diff i hy ht)
    top := ?_
    seed := ?_ },rfl⟩
  · intro x hx t ht
    rw [d.at_point _ hx]
    apply Bracket.bound
    intro y hy
    exact (Complex.abs_re_le_norm _).trans (bd _ (p.hol y hy) (p.bound y hy) _ (p.inner ht))
  · filter_upwards [seed,(eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h low small ph
    intro t ht
    have st : t ∈ Ioc 0 (p.ρ/4) :=
      ⟨(half_pos (show 0 < h from ph)).trans ht.1,ht.2.trans small.le⟩
    rw [d.fixed _ ha ma,← (p.diff 0 orig st).deriv]
    exact low t ht

end PeriodFamily

end PlasmaLean.Circular.CoilControl
