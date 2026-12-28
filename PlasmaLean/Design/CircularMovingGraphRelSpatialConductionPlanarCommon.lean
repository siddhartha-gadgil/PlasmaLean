/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarEnvelope

/-! # A common phase bound for arbitrary incident steps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open MaxwellGroup
open scoped NNReal ENNReal

/-- Retain the common phase ceiling through the final packaging in
`Column.realize`. The bound precedes the choice of the field
and both seeds. -/
theorem uniform_realization (d : Calibrated) (par : Parameters) (pt : 0 < T)
    (hm : 0 < M) (fuel : M ≤ par.A) (hp : max 215000 Transfer.Sensors.reach ≤ P)
    (e D : ℝ) (pz : 0 ≤ Z) {α : Fin 6 → ℝ} (pos : ∀ i, 0 ≤ α i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, referenceCap e M P D T par ≤ L →
      ∀ {l r : Seed (charges e)} {H : ℝ → Space}, Fits l M P → Fits r M P →
        Column.Incident D H →
        ∃ w : Realization T e M P D Z L d par (fun i s => α i/s^3) H l r, w.C = C := by
  obtain ⟨N,pN,o⟩ := prepare e d par hm pt.le hp
  let C := max (M+T*N) ((par.loss+Transfer.Sensors.shift par)*(M+T*N)+N)
  have pc : 0 ≤ C := (by positivity : 0 ≤ M+T*N).trans (le_max_left _ _)
  refine ⟨C,pc,?_⟩
  intro L large l r H f₁ f₂ inc
  obtain ⟨me,bd,tangent,Hm,Hp,step⟩ := inc
  let rate (i : Fin 6) (s : ℝ) := α i/s^3
  have hr (i) : Measurable (rate i) := by unfold rate; fun_prop
  have ct (i) : ContinuousOn (rate i) (Ioi 0) :=
    continuousOn_const.div (continuousOn_id.pow 3) fun _ h => pow_ne_zero _ (mem_Ioi.mp h).ne'
  have sg : Pulse.Sample.Singular L rate :=
    fun i => ⟨α i,Bath.AngleTest.inverse_cube _ (pos i)⟩
  have pos (i) (s : ℝ) (p : 0 < s) : 0 ≤ rate i s := div_nonneg (pos i) (pow_nonneg p.le _)
  have lp := (referenceCap_lt e M P D T par).trans_le large
  have pl := (referenceCap_pos e M P D T par).trans_le large
  obtain ⟨s,⟨a⟩,box,fast,outer,gate,plateau⟩ := o L
  let b := Z+10+2*T
  let R := b+T+3+2*(b+1)
  let W := (R+T+T+1)+T+2+2*(R+T+T+1)
  have span : Z+10+2*T ≤ b := le_rfl
  have space : b+T+3+2*(b+1) ≤ R := le_rfl
  have wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W := le_rfl
  obtain ⟨x₀,v,δ,h,k,u,f,t,S,F,z,g,j,eq,sl,pd,δlim,unit,small,shrink,run,w,lim,ps,sample⟩ :=
    extract_sample (C := C) masses masses_pos a hr pt lp pl f₁ f₂ me bd tangent pz span
      space wide ct pos (le_max_left _ _) (le_max_right _ _) box fuel fast outer
  obtain ⟨sym,Y,φ,mono,strict,lip,conv,_,ident,aeid,_⟩ := sample_limit
    (G := fun _ => Mild.combined par (s.theta d) (s.gain d par)) (a := fun _ => a)
    (x₀ := fun _ => x₀) (hr := hr) (δ := δ) (k := k) (u := u) (f := f)
    run unit small pd w (fun _ => sl) lim sample shrink pz span (fun _ => init_out eq)
    (fun _ => j) tangent bd wide (by linarith) sg lp.le
  have law := sample_product (b := b) run unit small pd w j lim sample box fuel gate plateau
    δlim sg shrink bd tangent step wide (by linarith) (by linarith) mono conv aeid
  obtain ⟨same,tested,bounds,full⟩ := sample_continue run unit small pd w sl lim ps
    sample lp f₁ f₂ eq me bd tangent pz span space wide strict conv ident law
    ((referenceCap_large f₁ f₂ pt.le D par).trans_le large)
  subst S
  have bound := kinetic_limit_bound pt le_rfl tested bounds ⟨me,bd⟩
    (lineLaunch_energy l r Z) (launchCeiling_nonneg _ _) (lineLaunch_neutral l r Z)
    (fun y hy => ident y ⟨hy.1.le,hy.2⟩)
  refine ⟨⟨pt,pz,b,R,W,span,space,wide,bd,tangent,⟨Hm,Hp,step⟩,hr,sg,N,C,s,a,
    box,fuel,gate,plateau,x₀,v,j,eq,sl,δ,h,k,u,f,t,pd,δlim,unit,small,shrink,run,w,
    F,z,φ,g,Y,sample,sym,mono,conv,full,?_,tested,lip,aeid,?_⟩,rfl⟩
  · exact sym.bounds sample.bound sample.regional.states.2 (lineLaunch_supported f₁ f₂ lp.le Z)
  exact fun t ht x => (bound t ht x).trans (driven_le f₁ f₂ pt.le)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
