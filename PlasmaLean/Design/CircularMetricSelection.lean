/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricCompat

/-! # Pressure selection for a periodic inverse metric with positive azimuthal speed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace MetricData
variable (g : MetricData)

def Selected (d : Settings) (a r : ℝ) :=
  ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
    Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
    ∀ t ∈ T, ∃ x ∈ patch a (2*d.γ) 1, Irrational x ∧
      ∃ G : TiltGraph (g.H t) (g.V t) (1/2) 2 x 0,
        g.Trace t x r G ∧ AnalyticOnNhd ℝ G.F univ ∧ AnalyticOnNhd ℝ G.A univ

theorem select {p : Label} {r R : ℝ} (reg : g.Regular) (hr : 0 < r)
    (safe : g.Margin p R r) {d : Settings} (u : Seed d)
    (small : d.r/2 ≤ R) (fit : g.Matches u p) (tube : u.setup.Tube u.a) :
    g.Selected d u.a r := by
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
  obtain ⟨T,mt,pt,lim,good⟩ := u.analytic_selection_on (fun t S => S = g.safe t r)
    (by positivity : 0 < l/B^3) (by positivity : 0 < L/r^3) tube compat
  refine ⟨T,mt,pt,lim,?_⟩
  intro t ht
  obtain ⟨x,hx,irr,U,eq,G,inside,af,aa⟩ := good t ht
  rw [eq] at inside
  exact ⟨x,hx,irr,G,trace reg.pos hr G inside,af,aa⟩

theorem selection (reg : g.Regular) (p q : Label) {δ B : ℝ} (pd : 0 < δ)
    (bd : ∀ z, |p z| ≤ B) (energy0 : ∀ z, g.energy z (p z) (q z) = g.e z)
    (az : ∀ z, δ ≤ g.b z*p z + g.c z*q z)
    (uc : UniformContinuousOn (Function.uncurry (g.disc 0)) {w : Phase | |w.2| ≤ B+1}) :
    ∃ R : ℝ, 0 < R ∧ ∀ {d : Settings} (u : Seed d), d.r/2 ≤ R →
      g.Matches u p → u.setup.Tube u.a → g.Selected d u.a (δ/2) := by
  have seed (z) : δ^2 ≤ g.disc 0 z (p z) := by
    have he : g.energy z (p z) (q z) = g.level 0 z := by simpa [level] using energy0 z
    rw [(g.branch_of_energy (reg.pos z) he (pd.trans_le (az z))).1]
    exact pow_le_pow_left₀ pd.le (az z) _
  obtain ⟨R,pr,safe⟩ := g.margin p pd bd seed reg.pos uc
  exact ⟨R,pr,fun u => g.select reg (half_pos pd) safe u⟩

end MetricData

end PlasmaLean.Circular.CoilControl.Newton
