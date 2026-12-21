/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWindingFamily
public import PlasmaLean.Design.CircularWindingTrace

/-! # Realizing the full local period family on an analytic torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace MetricData
variable (g : MetricData)

def Windings (a γ r : ℝ) :=
  ∃ R : ℝ, ∃ F : ℝ → ℂ → ℂ, Nonempty (PeriodFamily a (2*γ) R F) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ patch a (2*γ) R,
      ∃ G : TiltGraph (g.H t) (g.V t) (1/2) 2 x (F x t).re,
        g.Winding t x r (F x t).re G ∧ AnalyticOnNhd ℝ G.F univ ∧ AnalyticOnNhd ℝ G.A univ

theorem windings {p : Label} {r R : ℝ} (reg : g.Regular) (hr : 0 < r)
    (safe : g.Margin p R r) {d : Settings} (u : Seed d)
    (small : d.r/2 ≤ R) (fit : g.Matches u p) (tube : u.setup.Tube u.a) :
    g.Windings u.a d.γ r := by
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
  refine ⟨D,F,p,?_⟩
  filter_upwards [good] with t ht
  obtain ⟨U,eq,ok⟩ := ht
  intro x hx
  obtain ⟨G,inside,af,aa⟩ := ok x hx
  rw [eq] at inside
  exact ⟨G,winding reg.pos hr G inside,af,aa⟩

theorem winding_range (reg : g.Regular) (p q : Label) {δ B : ℝ} (pd : 0 < δ)
    (bd : ∀ z, |p z| ≤ B) (energy0 : ∀ z, g.energy z (p z) (q z) = g.e z)
    (az : ∀ z, δ ≤ g.b z*p z + g.c z*q z)
    (uc : UniformContinuousOn (Function.uncurry (g.disc 0)) {w : Phase | |w.2| ≤ B+1}) :
    ∃ R : ℝ, 0 < R ∧ ∀ {d : Settings} (u : Seed d), d.r/2 ≤ R →
      g.Matches u p → u.setup.Tube u.a → g.Windings u.a d.γ (δ/2) := by
  have seed (z) : δ^2 ≤ g.disc 0 z (p z) := by
    have he : g.energy z (p z) (q z) = g.level 0 z := by simpa [level] using energy0 z
    rw [(g.branch_of_energy (reg.pos z) he (pd.trans_le (az z))).1]
    exact pow_le_pow_left₀ pd.le (az z) _
  obtain ⟨R,pr,safe⟩ := g.margin p pd bd seed reg.pos uc
  exact ⟨R,pr,fun u => g.windings reg (half_pos pd) safe u⟩

end MetricData

namespace Surface
variable {g : MetricData} {ω : ℝ} (a : Surface g ω)

/- All neighbourhoods and Newton estimates are chosen in the proof. -/
include a in
theorem windings {γ : ℝ} (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1) :
    ∃ r : ℝ, 0 < r ∧ g.Windings ω γ r := by
  obtain ⟨δ,B,pd,bd,az⟩ := ComplexMetric.speed a.ext a.reg a.per a.hs a.smooth a.w a.y a.az
  obtain ⟨R,pr,sel⟩ := g.winding_range a.reg a.p a.q pd bd a.en az
    (ComplexMetric.uniform_disc a.ext a.reg a.per B)
  obtain ⟨d,u,dg,ua,small,fit,h⟩ := a.prepare pg lg ha pr
  have good := sel u small fit h
  unfold MetricData.Windings at good
  rw [dg,ua] at good
  exact ⟨δ/2,half_pos pd,good⟩

end Surface

def WindingFamily (K B : Map3) (ω γ : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∃ R : ℝ, ∃ F : ℝ → ℂ → ℂ, Nonempty (PeriodFamily ω (2*γ) R F) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ patch ω (2*γ) R,
      Nonempty (WindingTrace K B t x r (F x t).re)

theorem ImmersedSeed.windings {K B : Map3} {ω γ : ℝ} (h : ImmersedSeed K B ω)
    (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1) : WindingFamily K B ω γ := by
  obtain ⟨s⟩ := h.surface
  obtain ⟨r,pr,R,F,p,ok⟩ := s.windings pg lg ha
  refine ⟨r,pr,R,F,p,?_⟩
  filter_upwards [ok] with t ht
  intro x hx
  obtain ⟨G,tr,af,aa⟩ := ht x hx
  exact h.realizeWinding tr af aa

end PlasmaLean.Circular.CoilControl.Newton
