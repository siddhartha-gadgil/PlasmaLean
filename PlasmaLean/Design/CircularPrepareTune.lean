/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareData


/-! # Choosing a common schedule on a frequency patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

open Topology

structure Settings where
  s : ℝ
  ρ : ℝ
  L : ℝ
  B : ℝ
  m : ℝ
  M : ℝ
  γ : ℝ
  r : ℝ
  ps : 0 < s
  disc : 0 < ρ
  hL : 0 ≤ L
  hB : 0 ≤ B
  hm : 0 < m
  hM : 0 ≤ M
  hp : 0 < γ
  hg : γ ≤ 1
  hr : 0 < r
  cap : r ≤ 1/2

def Settings.plan (d : Settings) {σ e A D : ℝ} (run : Schedule d.s σ e A D d.r) : Plan :=
  ⟨d.s,σ,e,A,D,d.r,d.ρ,d.L,d.B,d.m,d.M,d.γ,d.hp,d.hg,d.hm,d.hM,d.hL,d.hr,d.cap,d.disc,run⟩

theorem Settings.tune (d : Settings) (a : ℝ) :
    ∃ (σ e A D : ℝ) (run : Schedule d.s σ e A D d.r), 0 < e ∧
      ∀ ω ∈ patch a (2*d.γ) 1, Allowed (d.plan run) ω := by
  have l := d.hL
  have b := d.hB
  have r := d.hr
  let K := Scale.C d.γ d.M d.m
  have pk : 0 < K := by
    have := d.hp
    have := d.hm
    have := d.hM
    unfold K Scale.C Scale.C₂ Scale.Cβ Scale.Cr Scale.C₁
    positivity
  let U := 3*d.L^2 + 2*d.L + 2 + (|a|+1)
  have pu : 0 < U := by unfold U; positivity
  let A := 2*(3*K + 16*d.B*(U*K/d.r)^2)
  let D := 2*U*K
  obtain ⟨σ,hσ,lt⟩ := exists_between (lt_min zero_lt_one (div_pos d.ps (by norm_num : (0:ℝ) < 8)))
  have sched := schedule_exists hσ (lt_min_iff.mp lt).1.le
    (show 8*σ < d.s by linarith [(lt_min_iff.mp lt).2])
    (show 0 < A by unfold A; positivity) (show 0 < D by unfold D; positivity) d.hr
  obtain ⟨e,⟨run⟩,pe⟩ := (sched.and (eventually_mem_nhdsWithin)).exists
  refine ⟨σ,e,A,D,run,pe,?_⟩
  rintro ω ⟨hw,lower,upper⟩
  have abs_le : |ω| ≤ |a|+1 := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self a,neg_le_abs a]
  have mem : ω ∈ retained d.γ 3 := by simpa using hw
  refine ⟨mem,?_,?_⟩
  · change 2*(3*K + 16*d.B*((3*d.L^2 + 2*d.L + 2 + |ω|)*K/d.r)^2) ≤ A
    unfold A U
    gcongr
  · change 2*(3*d.L^2 + 2*d.L + 2 + |ω|)*K ≤ D
    unfold D U
    gcongr

end PlasmaLean.Circular.CoilControl.Newton
