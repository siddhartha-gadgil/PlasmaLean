/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledCollar
public import PlasmaLean.Design.CircularCoincidentDrift

/-! # Zero poloidal period and a common collar on a density-one set of drops -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Filter Topology Fields MeasureTheory Real Forms Vacuum Metric CoilControl
open PlasmaLean.Circular.CoilControl.Newton

theorem uniform_total {R z : ℝ → ℝ → ℝ} {ω γ : ℝ} {B : Space → Space} {U : Set Space}
    (emb : EmbeddedTorus R z) (vac : VacuumField U B) (sub : range (torusMap R z) ⊆ U)
    (seed : ImmersedSeed (torusMap R z) (B ∘ torusMap R z) ω)
    (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1) :
    ∃ r H δ D : ℝ, 0 < r ∧ 0 < H ∧ 0 < δ ∧ 0 < D ∧
      ∃ T : Set ℝ, T ⊆ Ioi 0 ∧
        Tendsto (fun y => (volume (T ∩ Ioc 0 y)).toReal / y) (𝓝[>] 0) (𝓝 1) ∧
        ∀ t ∈ T, ∃ y ∈ retained γ 3, |y-ω| < H*t ∧
          ∃ (a : WindingTrace (torusMap R z) (B ∘ torusMap R z) t y r 0)
            (V : Space → Space), VacuumField (thickening δ (range (torusMap R z))) V ∧
              (∀ w, V (torusMap R z w) = a.X w) ∧
              ∀ p ∈ thickening δ (range (torusMap R z)), ‖V p - B p‖ ≤ t*D ∧
                ‖fderiv ℝ V p - fderiv ℝ B p‖ ≤ t*D := by
  obtain ⟨a,eq,σ,pσ,an,_⟩ := seed.scaled_surface
  obtain ⟨r,pr,s,L,C,δ,e,R₀,ps,pC,pδ,pe,F,⟨P⟩,ok⟩ := a.scaled_family pg lg ha
  have pγ : 0 < 2*γ := by positivity
  obtain ⟨H,pH,drift⟩ := P.zero_drift pγ ha
  let J := 2*H/e+2/δ
  have pj : 0 < J := by unfold J; positivity
  have je : H ≤ J*e/2 := by unfold J; field_simp; nlinarith
  have jd : 1 < J*δ := by unfold J; field_simp; nlinarith
  let D := J*C
  have pd : 0 < D := mul_pos pj pC
  let Q := fun t y : ℝ => D*t/2 < σ/8 ∧ |y| ≤ |ω|+1 ∧ |y-ω| < H*t ∧
    ∃ b : WindingTrace (torusMap R z) (B ∘ torusMap R z) t y r 0,
      PotentialControl b.F a.l.W (s/2) L (D*t) y
  have tiny (A M : ℝ) (pm : 0 < M) : ∀ᶠ t : ℝ in 𝓝[>] 0, A*t < M :=
    (show Continuous (fun t : ℝ => A*t) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simpa using pm : A*0 < M))
  have good : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ patch ω (2*γ) R₀, (F y t).re = 0 → Q t y := by
    filter_upwards [ok,drift,tiny J 1 one_pos,tiny H 1 one_pos,
      tiny D (min (σ/4) (min (s/4) (1/2))) (by positivity),self_mem_nhdsWithin]
      with t gt dt cap ht small pt y hy zero
    change 0 < t at pt
    have near := dt y hy zero
    have lo : |y-ω| ≤ J*t*e/2 :=
      near.le.trans ((mul_le_mul_of_nonneg_right je pt.le).trans_eq (by ring))
    have disc : |t| < J*t*δ := by
      rw [abs_of_pos pt]
      convert mul_lt_mul_of_pos_right jd pt using 1 <;> ring
    have get := gt y hy (near.trans ht).le (J*t) (mul_pos pj pt) cap.le lo disc
    rw [zero,show J*t*C = D*t by unfold D; ring] at get
    obtain ⟨G,tr,af,aa,ctl⟩ := get
    obtain ⟨b,be⟩ := seed.realizeWithPotential tr af aa
    simp only [lt_min_iff] at small
    refine ⟨by linarith [small.1],by linarith [abs_sub_abs_le_abs_sub y ω],near,b,?_⟩
    rw [be]
    exact ctl.potential ps (by linarith [small.2.1]) small.2.2.le
  obtain ⟨T,_,pos,lim,give⟩ := select_period pγ (by linarith) ha P good
  let I := ↥T
  let scale (i : I) := i.val
  have positive (i : I) : 0 < scale i := pos i.property
  have get (i : I) := give i.val i.property
  unfold Q at get
  choose y my _ _ small cap near A ctrl using get
  obtain ⟨Z,bound,sl⟩ := PotentialControl.uniform ctrl an pσ (half_pos ps) pd positive small cap
  rw [eq] at sl
  obtain ⟨d,N,pd',pN,V,v,val,bd⟩ := Cauchy.uniform_winding emb vac sub seed A scale
    (fun i => (positive i).ne') (uniform_trace_gradient seed A scale bound sl)
  refine ⟨r,H,d,N,pr,pH,pd',pN,T,pos,lim,?_⟩
  intro t ht
  let i : I := ⟨t,ht⟩
  have ret := (my i).1
  rw [mul_div_cancel_left₀ γ two_ne_zero] at ret
  refine ⟨y i,ret,near i,A i,V i,v i,fun w => val w i,?_⟩
  intro p hp
  simpa only [abs_of_pos (positive i)] using bd p hp i

end PlasmaLean.Circular.Construction.Flow
