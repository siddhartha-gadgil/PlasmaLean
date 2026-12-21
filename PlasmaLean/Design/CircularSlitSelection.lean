/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitPrepare
public import PlasmaLean.Design.CircularSlitSpeed
public import PlasmaLean.Design.CircularSlitUniform

/-! # Analytic pressure selection from real seed equations on a torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Surface
variable {g : MetricData} {ω : ℝ} (a : Surface g ω)

/- All neighbourhoods and Newton estimates are chosen in the proof. -/
include a in
theorem selection {γ : ℝ} (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ x ∈ patch ω (2*γ) 1, Irrational x ∧
        ∃ G : TiltGraph (g.H t) (g.V t) (1/2) 2 x 0,
          g.Trace t x r G ∧ AnalyticOnNhd ℝ G.F univ ∧ AnalyticOnNhd ℝ G.A univ := by
  obtain ⟨δ,B,pd,bd,az⟩ := ComplexMetric.speed a.ext a.reg a.per a.hs a.smooth a.w a.y a.az
  obtain ⟨R,pr,sel⟩ := g.selection a.reg a.p a.q pd bd a.en az
    (ComplexMetric.uniform_disc a.ext a.reg a.per B)
  obtain ⟨d,u,dg,ua,small,fit,h⟩ := a.prepare pg lg ha pr
  have good := sel u small fit h
  unfold MetricData.Selected at good
  rw [dg,ua] at good
  exact ⟨δ/2,half_pos pd,good⟩

end Surface

end PlasmaLean.Circular.CoilControl.Newton
