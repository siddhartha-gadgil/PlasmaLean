/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSolution

/-! # Construction of a full-time planar reference at a common finite momentum stop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Average (Spacetime)
open Kernel.Local.Reaction Planar

variable {T M N P R W D b Z e S L C : ℝ} {t δ h : ℕ → ℝ}
    {angle : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (angle i)}
    {p : 0 ≤ T} {k : ℕ → MaxwellGroup.Kernel}
    {x₀ : Total} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    {H : ℝ → Space} {v : MemLp (traceField axis W H) 2 volume}
    {s : Transfer.Sensors} {par : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z φ : ℕ → ℕ} {g : Fin 6 → Spacetime → Space → ℝ}
    {l r : Seed (charges e)} {Y : Screen} {d : Calibrated}
    {a : Source (charges e) T (par.loss + Transfer.Sensors.shift par) M N P
      (Mild.combined par (s.theta d) (s.gain d par))}
    {Hm Hp : Space}



/-- The two-sided reference exists for any width of the launch interval and
any time horizon. All fields and sources use the same six distributions.
The momentum threshold does not depend on the traces, the observation
interval or the angular regularization. -/
theorem realize (d : Calibrated) (par : Parameters) (pt : 0 < T)
    (hm : 0 < M) (fuel : M ≤ par.A) (hp : max 215000 Transfer.Sensors.reach ≤ P)
    (f₁ : Fits l M P) (f₂ : Fits r M P) (pz : 0 ≤ Z)
    (me : Measurable H) (bd : ∀ y, ‖H y‖ ≤ D) (tangent : ∀ y, H y 2 = 0)
    (step : ∀ y, H y = if y < 0 then Hm else Hp)
    (hr : ∀ i, Measurable (angle i)) (ct : ∀ i, ContinuousOn (angle i) (Ioi 0))
    (pos : ∀ i, ∀ v > 0, 0 ≤ angle i v)
    (large : referenceCap e M P D T par ≤ L)
    (sg : Pulse.Sample.Singular L angle) :
    Nonempty (Realization T e M P D Z L d par angle H l r) := by
  have lp := (referenceCap_lt e M P D T par).trans_le large
  have pl := (referenceCap_pos e M P D T par).trans_le large
  obtain ⟨N,_,o⟩ := prepare e d par hm pt.le hp
  obtain ⟨s,⟨a⟩,box,fast,outer,gate,plateau⟩ := o L
  let b := Z+10+2*T
  let R := b+T+3+2*(b+1)
  let W := (R+T+T+1)+T+2+2*(R+T+T+1)
  let C := max (M+T*N) ((par.loss+Transfer.Sensors.shift par)*(M+T*N)+N)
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
  refine ⟨pt,pz,b,R,W,span,space,wide,bd,tangent,⟨Hm,Hp,step⟩,hr,sg,N,C,s,a,
    box,fuel,gate,plateau,x₀,v,j,eq,sl,δ,h,k,u,f,t,pd,δlim,unit,small,shrink,run,w,
    F,z,φ,g,Y,sample,sym,mono,conv,full,?_,tested,lip,aeid,?_⟩
  · exact sym.bounds sample.bound sample.regional.states.2 (lineLaunch_supported f₁ f₂ lp.le Z)
  exact fun t ht x => (bound t ht x).trans (driven_le f₁ f₂ pt.le)

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
