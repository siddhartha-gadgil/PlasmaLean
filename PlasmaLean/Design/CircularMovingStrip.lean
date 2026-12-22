/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingBranchUniform

/-! # Phase normalization of nearby tori on a common strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

theorem banded_strip {T : Plane → Plane} {ρ : Plane → ℝ} {f : ℝ → ℝ} {H : ℝ ≃o ℝ}
    {Ω σ c r γ : ℝ} (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (pc : 0 < c) (pr : 0 < r)
    (dt : ∀ q ∈ band f r, DifferentiableAt ℝ T q)
    (tw : ∀ q ∈ band f r, c < σ * deriv (fun u => (T (q.1,u)).1) q.2)
    (prep : PreparedGraph (band f r) T ρ H (f ∘ H) Ω)
    (hit : IntersectionData T H (f ∘ H)) (pg : 0 < γ) :
    ∃ b D ε δ : ℝ, 0 < b ∧ 0 < D ∧ 0 < ε ∧ 0 < δ ∧
      let U := {ω : ℝ | |ω-Ω| < δ ∧ ω/(2*π) ∈ CoilControl.retained γ 6}
      ∃ (Y : ℝ → ℂ → Angles) (s : ℝ → ℝ),
        (∀ ω ∈ U, StripLift T H (f ∘ H) ω ε b (Y ω) ∧ (traceReal (Y ω) (s ω)).1 = 0 ∧
          ∀ t, traceReal (Y ω) t ∈ band f r) ∧
        ∀ ω ∈ U, ∀ ν ∈ U, ∀ z : ℂ, |z.im| < b →
          ‖Y ν (z+s ν) - Y ω (z+s ω)‖ ≤ D*|ν-ω| := by
  have ai : AnalyticOnNhd ℝ (f ∘ H) univ := fun t _ => (af _ trivial).comp (ah t trivial)
  let X := fun t => (H t,f (H t))
  have cx : Continuous X := H.continuous.prodMk ai.continuous
  have dx (t) : X (t+2*π) = X t + ((2*π,0):Plane) := by simp [X,dh,pf (H t)]
  obtain ⟨ε,pe,stay⟩ := stay_real (H := H) (I := f ∘ H) (band_open af.continuous r)
    (fun y => by simp [band,pf y.1]) cx dx (fun t => by simp [band,pr])
  obtain ⟨b,D,A,pa,pb,pD,get⟩ := close_pair prep hit ah ai dh (fun t => by simp [dh,pf (H t)]) low pg pe
  have same {Y Z : ℂ → Angles} {ω : ℝ} (freq : ω/(2*π) ∈ CoilControl.retained γ 6)
      (y : StripLift T H (f ∘ H) ω ε b Y) (z : StripLift T H (f ∘ H) ω ε b Z) :
      ∃ v : ℝ, ∀ u : ℂ, |u.im| < b → Y u = Z (u+v) := by
    obtain ⟨v,eq⟩ := y.1.unique_shift z.1 (CoilControl.retained_irrational pg freq) pc dt tw
      (fun t => stay t _ ((y.1.2.2.2.2 t).1)) (fun t => stay t _ ((z.1.2.2.2.2 t).1))
    exact ⟨v,translate_unique y.2.1 z.2.1 y.2.2 z.2.2 eq⟩
  have ev : ∀ᶠ p : Plane in 𝓝 (Ω,Ω),
      p.1/(2*π) ∈ CoilControl.retained γ 6 → p.2/(2*π) ∈ CoilControl.retained γ 6 →
      let L := fun ω => StripLift T H (f ∘ H) ω ε b
      (∃ Y, L p.1 Y ∧ ∀ z : ℂ, |z.im| < b → ‖deriv Y z‖ ≤ A) ∧ (∃ Z, L p.2 Z) ∧
      ∀ Y Z, L p.1 Y → L p.2 Z → ∃ v : ℝ, ∀ z : ℂ, |z.im| < b →
        ‖Z (z+v)-Y z‖ ≤ D*|p.2-p.1| := by
    filter_upwards [get] with p pair
    intro f₁ f₂ L
    obtain ⟨A,B,ha,hb,sl,bd⟩ := pair f₁ f₂
    refine ⟨⟨A,ha,fun u hu => (sl u hu).1⟩,⟨B,hb⟩,?_⟩
    intro Y Z y z
    obtain ⟨s,hs⟩ := same f₁ y ha
    obtain ⟨t,ht⟩ := same f₂ hb z
    refine ⟨s+t,?_⟩
    intro u hu
    have mem : |(u+s).im| < b := by simpa using hu
    rw [hs u hu,Complex.ofReal_add,← add_assoc,← ht _ mem]
    exact bd _ mem
  obtain ⟨δ,pδ,near⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨b,(8*A+1)*D,ε,δ,pb,by positivity,pe,pδ,?_⟩
  intro U
  have dist' {ω ν : ℝ} (x : ω ∈ U) (y : ν ∈ U) : dist (ω,ν) (Ω,Ω) < δ := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨x.1,y.1⟩
  have get (ω) (x : ω ∈ U) : ∃ (Y : ℂ → Angles) (s : ℝ),
      StripLift T H (f ∘ H) ω ε b Y ∧ (traceReal Y s).1 = 0 ∧
      ∀ z : ℂ, |z.im| < b → ‖deriv Y z‖ ≤ A := by
    obtain ⟨Y,l,sl⟩ := (near (dist' x x) x.2 x.2).1
    obtain ⟨s,hs⟩ := degree_one two_pi_pos l.1.1.continuous.fst
      (fun t => congrArg Prod.fst (l.1.2.1 t)) 0
    exact ⟨Y,s,l,hs,sl⟩
  choose! Y s l hs sl using get
  refine ⟨Y,s,fun ω x => ⟨l ω x,hs ω x,fun t => stay t _ (((l ω x).1.2.2.2.2 t).1)⟩,?_⟩
  intro ω x ν y z hz
  obtain ⟨v,bd⟩ := (near (dist' x y) x.2 y.2).2.2 _ _ (l ω x) (l ν y)
  rw [mul_assoc]
  exact pin (l ν y) pb pa (sl ν y) (hs ω x) (hs ν y) bd z hz

theorem shifted_strip {T : Plane → Plane} {H I : ℝ → ℝ} {Ω a b d : ℝ} {X Y : ℂ → Angles}
    (l : StripLift T H I Ω a b Y) (pb : 0 < b) (pd : 0 ≤ d)
    (cx : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ X z)
    (rx : ∀ t, traceReal X t = (H t,I t))
    (s : ℝ) (cl : ∀ z : ℂ, |z.im| < b → ‖Y (z+s)-X z‖ ≤ d) :
    StripLift T H I Ω (d+d/(b/2)) b (fun z => Y (z+s)) := by
  let Z := fun z : ℂ => Y (z+s)
  have dz : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ Z z :=
    fun z h => (l.2.2 (z+s) (by simpa using h)).comp z (by fun_prop)
  have eq : traceReal Z = fun t => traceReal Y (t+s) := by
    ext t <;> simp [Z,traceReal]
  refine ⟨?_,fun t => by simp only [← Complex.ofReal_add]; exact l.2.1 _,dz⟩
  change LiftCurve _ _ _ _ _ (traceReal Z)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [eq]
    intro t _
    exact (l.1.1 (t+s) trivial).comp (f := fun u : ℝ => u+s) (x := t) (analyticAt_id.add analyticAt_const)
  · rw [eq]
    intro t
    dsimp only
    rw [add_right_comm,l.1.2.1]
  · rw [eq]
    intro t
    have dd := (l.1.1 (t+s) trivial).differentiableAt.fst.hasDerivAt
    have e := (dd.comp t ((hasDerivAt_id' t).add_const s)).deriv
    simp only [Function.comp_def,mul_one] at e
    dsimp only
    rw [e]
    exact l.1.2.2.1 _
  · rw [eq]
    intro t
    rw [l.1.2.2.2.1,add_right_comm]
  intro t
  have dtr {F : ℂ → Angles} (df : DifferentiableAt ℂ F t) :
      HasDerivAt (traceReal F) ((deriv F t).1.re,(deriv F t).2.re) t :=
    by
      have u : HasDerivAt (fun z => (F z).1) (deriv F t).1 (t:ℂ) := df.hasDerivAt.fst
      have v : HasDerivAt (fun z => (F z).2) (deriv F t).2 (t:ℂ) := df.hasDerivAt.snd
      exact u.real_of_complex.prodMk v.real_of_complex
  have m : |(t:ℂ).im| < b := by simp [pb]
  have q := dtr (cx _ m)
  rw [show traceReal X = fun t => (H t,I t) from funext rx] at q
  have bound (A B : Angles) : dist (A.1.re,A.2.re) (B.1.re,B.2.re) ≤ ‖A-B‖ := by
    rw [Prod.dist_eq,max_le_iff]
    simpa [Real.dist_eq] using And.intro
      ((Complex.abs_re_le_norm _).trans (norm_fst_le (A-B)))
      ((Complex.abs_re_le_norm _).trans (norm_snd_le (A-B)))
  constructor
  · rw [← rx t]
    exact (bound (Z t) (X t)).trans ((cl _ m).trans (le_add_of_nonneg_right (by positivity)))
  · have q₁ : HasDerivAt H (deriv X t).1.re t := q.fst
    have q₂ : HasDerivAt I (deriv X t).2.re t := q.snd
    rw [(dtr (dz _ m)).deriv, q₁.deriv, q₂.deriv]
    have est := strip_deriv (F := fun z => Z z - X z) (half_pos pb)
      (fun z hz => (dz z hz).sub (cx z hz)) cl (z := t) (by simp; linarith)
    change ‖deriv (Z-X) (t:ℂ)‖ ≤ _ at est
    rw [((dz _ m).hasDerivAt.sub (cx _ m).hasDerivAt).deriv] at est
    exact (bound _ _).trans (est.trans (le_add_of_nonneg_left pd))

end Persist
end PlasmaLean.Circular.Construction.Flow
