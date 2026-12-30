/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingSetup

/-! # One branch interval and both signs for each retained slope -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {g : MetricData} {κ γ : ℝ} {a : Surface g κ} {q : Plan} {u : Setup q}

structure Prepared {g : MetricData} {κ : ℝ} (a : Surface g κ) (γ : ℝ)
    {q : Plan} (u : Setup q) (d m M r : ℝ) : Prop extends Model a γ u where
  time : 0 < d
  radius : 0 < r
  low : 0 < m
  high : 0 < M
  domain : ∀ t : ℝ, |t| < d → ∃ U : Domain (g.H t) (g.V t) m M,
    U.S = g.safe t r ∧ u.Compatible t U

theorem models (a : Surface g κ) (pg : 0 < γ) (lg : γ ≤ 1)
    (hκ : κ ∈ retained (2*γ) 1) :
    ∃ q : Plan, ∃ u : Setup q, ∃ d m M r : ℝ, Prepared a γ u d m M r := by
  obtain ⟨δ,B,pδ,bd,az⟩ := ComplexMetric.speed a.ext a.reg a.per a.hs a.smooth a.w a.y a.az
  have seed (z) : δ^2 ≤ g.disc 0 z (a.p z) := by
    have he : g.energy z (a.p z) (a.q z) = g.level 0 z := by
      simpa [MetricData.level] using a.en z
    rw [(g.branch_of_energy (a.reg.pos z) he (pδ.trans_le (az z))).1]
    exact pow_le_pow_left₀ pδ.le (az z) _
  obtain ⟨R,pr,safe⟩ := g.margin a.p pδ bd seed a.reg.pos
    (ComplexMetric.uniform_disc a.ext a.reg a.per B)
  obtain ⟨q,u,small,h⟩ := setup a pg lg hκ pr
  have fit : g.FitsSetup u a.p := by
    refine ⟨⟨a.f,a.ext,h.ham,h.speed⟩,?_,?_⟩
    · intro t _
      rw [h.initial,a.id]
      funext z
      simp [slice]
    · intro t _
      rw [h.initial]
      exact a.w
  obtain ⟨d,m,M,pd,pm,pM,res⟩ := interval a.reg (half_pos pδ) safe small
    (fun _ => (h.initial _).trans (h.initial _).symm) fit
  exact ⟨q,u,d,m,M,_,h,pd,half_pos (half_pos pδ),pm,pM,res⟩

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
