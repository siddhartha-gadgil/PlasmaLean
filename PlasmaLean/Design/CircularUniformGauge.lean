/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGaugeStage

/-! # A bounded change of normal coordinate at every admissible scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation


theorem Solver.gauge {τ K : ℝ} (solve : Solver K τ) (ht : τ ≠ 0) (hK : 1 ≤ K) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 2 ≤ M ∧ |τ| ≤ M ∧
      ∀ {s r d : ℝ} {E : Plane → Plane} {X W : ℝ → Plane},
      GoodFrequency τ s r → s ≠ 0 → |s| ≤ 1 → 1 ≤ d →
      GaugeInput δ τ s (shift τ s r) d E X W →
      ∃ μ g, GaugeJets M τ s (shift τ s r) μ d E X W g := by
  obtain ⟨L,hL,low⟩ := log_jet τ 9 0
  obtain ⟨H,_,high⟩ := log_jet τ 267 9
  obtain ⟨ρ,M,hρ,m2,mt,tr⟩ := gauge_transform ht (K*(H*2))
  let δ := min (min ρ (ρ/(K*L))) (min (1/8) (1/(16*(|τ|+1))))
  have kp : 0 < K := by linarith
  have lp : 0 < L := by linarith
  have dp : 0 < δ := by unfold δ; positivity
  have dρ : δ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have dh : δ ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have dt : 2*δ*(|τ|+1) ≤ 1/8 := by
    have h : δ ≤ 1/(16*(|τ|+1)) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity)).mp h]
  have dk : K*(L*δ) ≤ ρ := by
    have h : δ ≤ ρ/(K*L) := (min_le_left _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity)).mp h]
  refine ⟨δ,M,dp,by linarith,m2,mt,?_⟩
  intro s r d E X W hf hs size hd i
  let Ω := shift τ s r
  have ha (x : ℝ) : 0 < multiplier τ s Ω E X W x ∧ |logFactor τ s Ω E X W x| ≤ 1/2 :=
    scaled_log size (i.factor dh dt x)
  have hw (t : ℝ) : |(W (t+Ω)).1-1| ≤ 1/2 := (i.lowW t).trans (by linarith)
  have u := i.u.weaken hd le_rfl (by linarith : δ ≤ 2)
  have v := i.v.weaken hd le_rfl (by linarith : δ ≤ 2)
  have jh := high hd le_rfl size hs i.w i.q u v hw (i.factor dh dt)
  have jl := low le_rfl (by linarith : δ ≤ 2) size hs (i.w.low (by norm_num) le_rfl)
    i.lowQ (i.u.low (by norm_num) le_rfl) (i.v.low (by norm_num) le_rfl) hw (i.factor dh dt)
  obtain ⟨m,f,j⟩ := solve hf hs (by norm_num : (1:ℝ)/4 ≤ 1)
    (jl.smooth.of_le (by norm_num)) jl.period
  have hm := j.data.abs_mean (fun x => (ha x).2)
  obtain ⟨lb,ub⟩ := gauge_bounds hm hs size
  have jf : Jet 264 6 d (K*(H*2)) f := j.reserve jh
  have sm : Jet 6 0 1 (K*(L*δ)) f := j.low jl
  refine ⟨_,_,tr hd lb ub jf (fun x => (sm.size x).trans dk) i.w i.q u
    (fun x => (i.lowW x).trans dρ) (fun x => (i.u.size x).trans dρ) ?_⟩
  intro x
  have e := j.centered.2.2 x
  rw [logFactor,one_mul,mul_sub,mul_div_cancel₀ _ (pow_ne_zero 2 hs)] at e
  have eq : Real.log (multiplier τ s Ω E X W x) + f x = f (x+Ω) + s^2*m := by
    unfold Ω
    linarith
  simpa only [Real.exp_add,Real.exp_log (ha x).1] using congrArg Real.exp eq

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
