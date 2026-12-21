/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledGraph
public import PlasmaLean.Design.CircularWindingFamily
public import PlasmaLean.Design.CircularWindingTrace

/-! # Controlled generating labels on the safe metric branch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace MetricData
variable (g : MetricData)

def ScaledFamily (ω γ r : ℝ) (W : Angular) :=
  ∃ s L C δ e R : ℝ, 0 < s ∧ 0 < C ∧ 0 < δ ∧ 0 < e ∧
    ∃ F : ℝ → ℂ → ℂ, Nonempty (PeriodFamily ω (2*γ) R F) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ patch ω (2*γ) R, |x-ω| ≤ 1 →
      ∀ a : ℝ, 0 < a → a ≤ 1 → |x-ω| ≤ a*e/2 → |t| < a*δ →
      ∃ G : TiltGraph (g.H t) (g.V t) (1/2) 2 x (F x t).re,
        g.Winding t x r (F x t).re G ∧ AnalyticOnNhd ℝ G.F univ ∧
        AnalyticOnNhd ℝ G.A univ ∧ Controlled G s L (a*C) Prod.fst W

theorem scaled {p : Label} {r R : ℝ} (reg : g.Regular) (hr : 0 < r)
    (safe : g.Margin p R r) {d : Settings} (u : Seed d)
    (small : d.r/2 ≤ R) (fit : g.Matches u p) (tube : u.setup.Tube u.a) :
    ∀ W : Angular, (∀ t, (u.seed t).X = Prod.fst) → (∀ t, (u.seed t).W = W) →
      g.ScaledFamily u.a d.γ r W := by
  obtain ⟨B,l,L,hb,hl,hL,bounds⟩ := g.uniform reg
  have compat : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ U : Domain (g.H t) (g.V t) (l/B^3) (L/r^3),
      U.S = g.safe t r ∧ u.setup.Compatible t U := by
    filter_upwards [(eventually_lt_nhds d.disc).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht one pos
    have pt : 0 < t := pos
    have mem : (t:ℂ) ∈ Metric.ball (0:ℂ) d.ρ := by
      simpa [Metric.mem_ball,abs_of_pos pt] using ht
    exact ⟨(bounds t ⟨pt.le,one.le⟩).domain hr hb hl,rfl,
      compatible fit hr small safe pt.le mem rfl⟩
  obtain ⟨D,F,p,good⟩ := u.winding_family (fun t S => S = g.safe t r)
    (by positivity : 0 < l/B^3) (by positivity : 0 < L/r^3) tube compat
  intro W ex ew
  let q := d.enlarge.plan (d.enlarge.choose u.a).run
  have pe : 0 < q.e := (d.enlarge.choose u.a).pos
  obtain ⟨δ,h⟩ := Setup.linear_window q pe
  refine ⟨d.s/2,d.L,d.r/2,δ,q.e,D,(show 0 < q.s/2 by linarith [q.run.init,q.run.pos 0,q.run.room 0]),half_pos d.hr,h.1,pe,F,p,?_⟩
  filter_upwards [good,compat] with t ht ct
  obtain ⟨U,eq,ok⟩ := ht
  obtain ⟨V,ve,cv⟩ := ct
  intro x hx le a pa ha near smallT
  obtain ⟨G,inside,_,_⟩ := ok x hx
  have patch1 : x ∈ patch u.a (2*d.γ) 1 := by
    obtain ⟨l,r⟩ := abs_le.mp le
    exact ⟨hx.1,by constructor <;> linarith⟩
  have seed : slice (u.wider.seed t).X = Prod.fst := by
    change slice (u.seed t).X = _
    rw [ex]
    funext z
    simp [slice]
  rw [eq,← ve] at inside
  obtain ⟨Y,iy,af,aa,b⟩ := Setup.controlled_graph (u := u.wider) h pa ha
    ((d.enlarge.choose u.a).ok x patch1) (u.move tube le) near smallT cv u.period seed
    (by positivity) (by positivity) G inside
  rw [ve] at iy
  refine ⟨Y,winding reg.pos hr Y iy,af,aa,?_⟩
  rw [← ex t,← ew t]
  exact b

end MetricData

end PlasmaLean.Circular.CoilControl.Newton
