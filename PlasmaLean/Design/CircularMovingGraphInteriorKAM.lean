/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorReal
public import PlasmaLean.Design.CircularMovingGraphInteriorTrial
public import PlasmaLean.Design.CircularMovingGraphInteriorStep
public import PlasmaLean.Design.CircularGapLarge

/-! # Exact analytic conjugacies for nearby interior return maps -/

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
open RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy


namespace InteriorSeed
variable {p : Poly} (s : InteriorSeed p)


open CoilControl

theorem rotation_retained : s.d.Ω / (2*π) ∈ retained (2*s.γ) 6 := by
  have e : Persist.offset s.d s.ι = s.d.Ω := by
    unfold Persist.offset
    rw [show (s.d.k : ℝ) - s.ι = s.d.Ω/(2*π) by linarith [s.d.label],
      mul_div_cancel₀ _ two_pi_pos.ne']
  rw [← e]
  apply retained_offset
  intro j hj k
  exact (div_le_div_of_nonneg_left (mul_pos two_pos s.pg).le (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast hj : (1:ℝ) ≤ j) (by norm_num : 1 ≤ 6))).trans
      (s.ret j hj k)

theorem exact_graph (vac : VacuumField domain (target p)) {a : ℝ} (la : s.Launched a) :
    ∃ (H I : ℝ → ℝ) (α b M d : ℝ), AnalyticOnNhd ℝ H univ ∧ AnalyticOnNhd ℝ I univ ∧
      (∀ t, H (t+2*π) = H t + 2*π) ∧ Function.Periodic I (2*π) ∧
      (∀ t, deriv H t ∈ Icc (1/2:ℝ) (3/2)) ∧ (∀ t, I t = s.f (H t)) ∧
      (∀ t, s.d.chart.C (H t,I t) = s.d.Z (t+α)) ∧
      (∀ t, s.d.chart.R (H t,I t) = (H (t+s.d.Ω),I (t+s.d.Ω))) ∧
      0 < b ∧ 1 ≤ M ∧ 0 < d ∧ ∀ η : ℝ, 0 < η → ∀ᶠ B in fields (target p) s.region,
        ReturnDisk B a → s.Dynamics B →
        ∃ P q Z, HolPatch (band s.f s.r) (s.lift B) (area s.d B) P q ∧
          Trial P Z q H I s.d.Ω (2*s.γ) M b d 0 ∧ CloseGraph Z H I η ∧
          ∀ z : ℂ, |z.im| < b → P (Z z) = Z (z+s.d.Ω) := by
  obtain ⟨H,I,α,δ,L,ah,ai,dh,pi,low,eq,phase,rot,pδ,pl,hit⟩ := s.intersection_trial vac la
  obtain ⟨r,C,pr,pc,get⟩ := s.patches vac
  have pg := mul_pos two_pos s.pg
  obtain ⟨M,d,hm,cm,pd,_,dr,step⟩ := s.uniform_steps ah dh low eq pg pr pc
  have pm := pc.trans_le cm
  let Y := fun t => (H t,I t)
  have ay : AnalyticOnNhd ℝ Y univ := fun t _ => (ah t trivial).prod (ai t trivial)
  obtain ⟨X,re,per,an⟩ := hol_curve ay (fun t => by simp [Y,dh,pi t])
  obtain ⟨w,A,pw,pa,hol⟩ := hol_bounds an per one_pos
  let v := min (w/2) (min (d/2/A) (d/2/(A/(w/2))))
  let σ := v/32
  have ps : 0 < σ := by unfold σ v; positivity
  have e : 32*σ = v := by unfold σ; ring
  have ws : 32*σ ≤ w/2 := e.le.trans (min_le_left _ _)
  have sd : A*(32*σ) ≤ d/2 :=
    (le_div_iff₀' pa).mp (e.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have sd' : A/(w/2)*(32*σ) ≤ d/2 := (le_div_iff₀' (by positivity)).mp
    (e.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨b,pb,solve⟩ := exact_for_small_trial (H := H) (I := I)
    (K := commonShear M (2*s.γ) s.c) (J := M/(2*s.γ)) s.rotation_retained pg hm pd pd
      (show 0 < 7*σ by positivity) pδ pl
  refine ⟨H,I,α,b,M,d,ah,ai,dh,pi,low,eq,phase,rot,pb,hm,pd,?_⟩
  intro η pη
  obtain ⟨ε,pe,run⟩ := solve η pη
  obtain ⟨u,pu,start⟩ := perturb_trial (H := H) (I := I) (Ω := s.d.Ω) re per pw pa
    (fun z hz => ⟨(hol z hz).1,(hol z hz).2.1⟩) pd pg pm pe ps ws sd sd'
  filter_upwards [hit,get,s.return_near vac (lt_min pu pd)] with B hb gb near disk dyn
  obtain ⟨P,q,h,patch⟩ := gb dyn
  have err (t : ℝ) : ‖P (center H I t) - center H I (t+s.d.Ω)‖ < min u d := by
    rw [center,center,residual_embed h,← dist_eq_norm,← rot,eq]
    exact near dyn _
  have trial := start h (fun t y hy => by
    rw [center,eq] at hy
    exact (patch _ _ (closedBall_subset_closedBall ((half_le_self pd.le).trans dr) hy)).mono cm)
    (fun t => (lt_min_iff.mp (err t)).1.le)
  obtain ⟨Z,tr,cl,sol⟩ := run _ P q X (hb disk dyn) h.agree re trial
    (step dyn h patch (fun t => (lt_min_iff.mp (err t)).2.le))
  exact ⟨P,q,Z,h,tr,cl,fun z hz => (sol z hz).1⟩

end InteriorSeed
end Persist
end PlasmaLean.Circular.Construction.Flow
