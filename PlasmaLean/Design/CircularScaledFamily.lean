/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledSurface
public import PlasmaLean.Design.CircularScaledMetric
public import PlasmaLean.Design.CircularWindingBand

/-! # Quadratic strip bounds along separated windings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Surface
variable {g : MetricData} {ω : ℝ} (a : Surface g ω)

/- All neighbourhoods and Newton estimates are chosen in the proof. -/
include a in
theorem scaled_family {γ : ℝ} (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1) :
    ∃ r : ℝ, 0 < r ∧ g.ScaledFamily ω γ r a.l.W := by
  obtain ⟨δ,B,pd,bd,az⟩ := ComplexMetric.speed a.ext a.reg a.per a.hs a.smooth a.w a.y a.az
  have seed (z) : δ^2 ≤ g.disc 0 z (a.p z) := by
    have he : g.energy z (a.p z) (a.q z) = g.level 0 z := by simpa [MetricData.level] using a.en z
    rw [(g.branch_of_energy (a.reg.pos z) he (pd.trans_le (az z))).1]
    exact pow_le_pow_left₀ pd.le (az z) _
  obtain ⟨R,pr,safe⟩ := g.margin a.p pd bd seed a.reg.pos (ComplexMetric.uniform_disc a.ext a.reg a.per B)
  obtain ⟨d,u,dg,ua,small,fit,h,init⟩ := a.scaled_prepare pg lg ha pr
  have good := g.scaled a.reg (half_pos pd) safe u small fit h a.l.W
    (fun t => by rw [init,a.id]) (fun t => by rw [init])
  rw [dg,ua] at good
  exact ⟨δ/2,half_pos pd,good⟩

include a in
theorem scaled_band {γ : ℝ} (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1) :
    ∃ r s L D c C : ℝ, 0 < r ∧ 0 < s ∧ 0 < D ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ x ∈ retained γ 3, u^2 < |x-ω| ∧ |x-ω| < 2*u^2 ∧
        0 < ω*(x-ω) ∧ ∃ b : ℝ, 0 < ω*b ∧ c*u^2 < |b| ∧ |b| < C*u^2 ∧
        ∃ G : TiltGraph (g.H (u^3)) (g.V (u^3)) (1/2) 2 x b,
          g.Winding (u^3) x r b G ∧ AnalyticOnNhd ℝ G.F univ ∧ AnalyticOnNhd ℝ G.A univ ∧
          Controlled G s L (D*u^2) Prod.fst a.l.W := by
  obtain ⟨r,pr,s,L,B,δ,e,R,ps,pB,pδ,pe,F,⟨P⟩,ok⟩ := a.scaled_family pg lg ha
  obtain ⟨c,C,pc,pC,band⟩ := P.separated pg lg ha
  refine ⟨r,s,L,4/e*B,c,C,pr,ps,by positivity,pc,pC,?_⟩
  have tiny : ∀ᶠ u : ℝ in 𝓝[>] 0, 2*u^2 < min 1 (e/2) :=
    (show Continuous (fun u : ℝ => 2*u^2) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simp [pe] : 2*(0:ℝ)^2 < min 1 (e/2)))
  filter_upwards [band,PeriodFamily.cube_lim.eventually ok,tiny,self_mem_nhdsWithin,
    (eventually_lt_nhds (by positivity : 0 < 4/e*δ)).filter_mono nhdsWithin_le_nhds]
    with u pick ht small pos win
  change 0 < u at pos
  obtain ⟨x,hx,lo,hi,sg,bg,bl,bh⟩ := pick
  have ret := hx.1
  rw [mul_div_cancel_left₀ γ two_ne_zero] at ret
  obtain ⟨one,two⟩ := lt_min_iff.mp small
  have cap : 4*u^2/e ≤ 1 := (div_le_iff₀ pe).mpr (by linarith)
  have near : |x-ω| ≤ 4*u^2/e*e/2 := by rw [div_mul_cancel₀ _ pe.ne']; linarith
  have disc : |u^3| < 4*u^2/e*δ := by
    rw [abs_of_pos (by positivity)]
    convert mul_lt_mul_of_pos_right win (sq_pos_of_pos pos) using 1 <;> ring
  obtain ⟨G,tr,af,aa,ctl⟩ := ht x hx (hi.trans one).le _ (by positivity) cap near disc
  rw [show 4*u^2/e*B = 4/e*B*u^2 by ring] at ctl
  exact ⟨x,ret,lo,hi,sg,_,bg,bl,bh,G,tr,af,aa,ctl⟩

end Surface

end PlasmaLean.Circular.CoilControl.Newton
