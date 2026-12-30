/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingNegative

/-! # Real restriction of the Newton labels on a signed pressure interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {g : MetricData} {p : Label} {r R m M : ℝ}

variable {q : Plan} {u : Setup q}

theorem interval (h : g.Regular) (pr : 0 < r) (safe : g.Margin p R r)
    (small : q.r/2 ≤ R) (same : ∀ t, u.seed t = u.seed 0)
    (fit : g.FitsSetup u p) :
    ∃ δ m M : ℝ, 0 < δ ∧ 0 < m ∧ 0 < M ∧
      ∀ t : ℝ, |t| < δ → ∃ U : Domain (g.H t) (g.V t) m M,
        U.S = g.safe t (r/2) ∧ u.Compatible t U := by
  obtain ⟨B,l,L,hB,hl,_,all⟩ := g.uniform h
  let d := (all 0 ⟨le_rfl,zero_le_one⟩).domain pr hB hl
  have ok : u.Compatible 0 d := MetricData.setup_compatible fit pr small safe le_rfl
    (by simpa using q.disc) rfl
  obtain ⟨δ,m,M,pδ,pm,pM,times⟩ := signed_domain h pr
  refine ⟨δ,m,M,pδ,pm,pM,fun t ht => ?_⟩
  obtain ⟨U,e,s⟩ := times t ht
  refine ⟨U,e,?_⟩
  intro z v near a b c d' f
  rw [same] at near
  have k := (ok z v (by simpa using near) a b c d' f).1
  have j := s k
  refine ⟨j,?_⟩
  rw [e] at j
  have hd : 0 < g.disc t (v.1.re,z.2) (Setup.momentum v).re :=
    lt_of_lt_of_le (by positivity : 0 < (r/2)^2) j
  have hp : (Setup.momentum v).im = 0 := by simp [Setup.momentum,Complex.div_im,c,f]
  obtain ⟨φ,H,hv,eq⟩ := fit.branch
  simpa only [Setup.momentum,hv,eq] using φ.restrict H t z v.1 (Setup.momentum v) a hp hd

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
