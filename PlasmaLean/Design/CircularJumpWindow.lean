/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpPrepare

/-! # A pressure interval and an analytic meridional period for each admissible winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric

namespace AffineSurface

def Window (g : MetricData) (ω γ β r : ℝ) :=
  ∃ C δ e : ℝ, 0 < C ∧ 0 < δ ∧ 0 < e ∧
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ x ∈ patch ω (2*γ) 1, |x-ω| ≤ a*e/2 →
      ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 (a*δ)) ∧
      (∀ v ∈ ball (0:ℂ) (a*δ), ‖B v-β‖ ≤ a*C) ∧
      ∀ t : ℝ, 0 ≤ t → t < a*δ →
        ∃ G : TiltGraph (g.H t) (g.V t) (1/2) 2 x (B t).re,
          g.Winding t x r (B t).re G ∧ AnalyticOnNhd ℝ G.F univ ∧ AnalyticOnNhd ℝ G.A univ

theorem window {g : MetricData} {ω β γ : ℝ} (a : AffineSurface g ω β)
    (pg : 0 < γ) (lg : γ ≤ 1) : ∃ r : ℝ, 0 < r ∧ Window g ω γ β r := by
  obtain ⟨d,N,pd,bd,az⟩ := ComplexMetric.speed a.ext a.reg a.per a.hs a.smooth a.w a.y a.az
  have seed (z) : d^2 ≤ g.disc 0 z (a.p z) := by
    have he : g.energy z (a.p z) (a.q z) = g.level 0 z := by
      simpa [MetricData.level] using a.en z
    rw [(g.branch_of_energy (a.reg.pos z) he (pd.trans_le (az z))).1]
    exact pow_le_pow_left₀ pd.le (az z) _
  obtain ⟨R,pr,safe⟩ := g.margin a.p pd bd seed a.reg.pos (ComplexMetric.uniform_disc a.ext a.reg a.per N)
  obtain ⟨q,u,eq,freq,small,fit,per,pe,get⟩ := a.prepare pg lg pr
  obtain ⟨δ,h⟩ := Setup.linear_window q pe
  obtain ⟨M,l,L,hm,hl,_,bounds⟩ := g.uniform a.reg
  let r := d/2
  have hr : 0 < r := half_pos pd
  refine ⟨r,hr,q.r/2,min δ 1,q.e,half_pos q.hr,lt_min h.1 one_pos,pe,?_⟩
  intro s ps hs x hx near
  obtain ⟨allow,tube⟩ := get x hx
  obtain ⟨B,an,control,graph⟩ := Setup.scaled_period_graph h ps hs allow tube
    (by rwa [freq]) (fun v _ => per v)
  have le := mul_le_mul_of_nonneg_left (min_le_left δ 1) ps.le
  refine ⟨B,an.mono (ball_subset_ball le),fun v hv => control v (ball_subset_ball le hv),?_⟩
  intro t pt ht
  have ot : t < 1 := ht.trans_le (by nlinarith [min_le_right δ (1:ℝ)])
  have lt : |t| < s*δ := by rw [abs_of_nonneg pt]; exact ht.trans_le le
  have mem : (t:ℂ) ∈ ball (0:ℂ) q.ρ := by
    simpa [mem_ball] using lt.trans_le ((h.le hs).trans (half_le_self q.disc.le))
  let U := (bounds t ⟨pt,ot.le⟩).domain hr hm hl
  obtain ⟨G,inside,af,aa,_⟩ := graph (U := U) (fit.label t mem) lt
    (MetricData.setup_compatible fit hr small safe pt mem rfl)
  exact ⟨G,MetricData.winding a.reg.pos hr G inside,af,aa⟩

end AffineSurface

end PlasmaLean.Circular.CoilControl.Newton
