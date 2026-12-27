/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnSpreadTable

/-! # Daughter moments in the retained launch law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff


open PlasmaLean.Circular.Construction.Flow.Persist.Burn
variable {d t T a n : ℝ} {k : ℝ → ℝ}

private def beta := Bosch.N/(Bosch.A+Bosch.N)
private def recoilCoeff :=
  beta + (1-2*beta)*((Bosch.D+Bosch.Tm)/(Bosch.A+Bosch.N))
private def offset := beta*17589-3500

open Bosch

private theorem raw_excess (pt : 0 < T) (z : PairV) :
    rawAlpha D Tm T A N z-3500 = offset + (beta*relE D Tm T z +
      recoilCoeff*comE D Tm T z) := by
  have e : recoil D Tm T A N z = (D+Tm)/(A+N)*comE D Tm T z := by
    unfold recoil impulse comE center
    have d := nominal_mass.hd
    have t := nominal_mass.ht
    have a := nominal_mass.ha
    have n := nominal_mass.hn
    field_simp
  rw [rawAlpha,nominal_mass.incident_eq pt,e]
  unfold relE comE offset recoilCoeff beta
  ring

theorem daughter_floor (pt : 0 < T) (z : PairV) :
    3540 ≤ alphaMean D Tm T A N z := by
  have h : 3540 ≤ rawAlpha D Tm T A N z := by
    have e := raw_excess pt z
    have d := nominal_mass.hd
    have t := nominal_mass.ht
    have p : 0 ≤ relE D Tm T z := by unfold relE relative; positivity
    have q : 0 ≤ comE D Tm T z := by unfold comE center; positivity
    have l : 40 ≤ offset := by norm_num [offset,beta,D,Tm,A,N]
    linarith only [e,l,mul_nonneg (by norm_num [beta,A,N] : 0 ≤ beta) p,
      mul_nonneg (by norm_num [recoilCoeff,beta,A,N,D,Tm] : 0 ≤ recoilCoeff) q]
  exact le_min (by norm_num) (le_trans h (le_max_right ..))

theorem daughter_excess (hT : T ∈ Icc 15 15.01)
    (ck : Continuous k) (bk : ∀ E, k E ∈ Icc 0 16.9)
    (off : ∀ E, E ∉ Ioo 8 90 → k E = 0)
    (h : average T (fun x => k x*x) ≤ average T k*48.5)
    (mg : Measurable (accepted window k D Tm T))
    (bg : ∀ z, accepted window k D Tm T z ∈ Icc 0 16.9)
    (pg : let μ := (window_filter.cut hT).law
          2.54 ≤ ∫ z, accepted window k D Tm T z ∂μ.prod μ) :
    let μ := (window_filter.cut hT).law
    ∃ m, LaunchExcess (μ.prod μ) (accepted window k D Tm T)
      (fun z => alphaMean D Tm T A N z-3500) m := by
  let cut := window_filter.cut hT
  let g := accepted window k D Tm T
  let E := relE D Tm T
  let K := comE D Tm T
  let w := fun z => k (E z)
  let R := fun z => beta*E z+recoilCoeff*K z
  let ξ := fun z => alphaMean D Tm T A N z - 3500
  let b := beta*48+recoilCoeff*(3*T/2)
  let M := ∫ z, g z ∂cut.law.prod cut.law
  have pt : 0 < T := by linarith [hT.1]
  have tab := energy_table nominal_mass.hd nominal_mass.ht pt ck bk off h
  have pm : 0 ≤ average T k := tab.norm ▸ integral_nonneg fun z => (bk _).1
  have pb : beta ∈ Icc (0:ℝ) 0.20133 := by norm_num [beta,A,N]
  have pc : recoilCoeff ∈ Icc (0:ℝ) 0.802 := by norm_num [recoilCoeff,beta,A,N,D,Tm]
  obtain ⟨i,l,j,r⟩ := tab.spread hT pm pb pc
  have loss : average T k ≤ M+0.00034 :=
    event_loss nominal_mass.hd nominal_mass.ht hT ck bk
  have low : 2.54 ≤ M := pg
  have le (z) : g z ≤ w z :=
    mul_le_of_le_one_left (bk _).1
      ((mul_le_of_le_one_right (window_filter.range _).1 (window_filter.range _).2).trans
        (window_filter.range _).2)
  have eq (z) (nz : g z ≠ 0) : ξ z = offset + R z := by
    have a := mul_right_cancel₀ nz (nominal_mass.alpha_weighted (k:=k) pt window_off z)
    unfold ξ
    rw [a]
    exact raw_excess pt z
  have d := nominal_mass.hd
  have t := nominal_mass.ht
  have pos (z) : 0 ≤ R z := add_nonneg
    (mul_nonneg pb.1 (by unfold E relE relative; positivity))
    (mul_nonneg pc.1 (by unfold K comE center; positivity))
  intro μ
  apply launch_excess_of_center (β:=offset) (c:=offset+b) mg bg
    (show 0 < M by linarith) ((alphaMean_measurable ..).sub measurable_const)
    (fun z => by
      have p := alphaMean_range D Tm T A N z
      simp only [Pi.sub_apply]
      constructor <;> linarith [p.1,p.2])
  · refine le_trans (cut.pair_upper cut (g:=fun z => g z*(ξ z-offset)) i ?_ ?_
      (mul_nonneg pm (by norm_num : (0:ℝ) ≤ 27.83)) l) ?_
    · intro z
      by_cases nz : g z = 0
      · simp [nz]
      rw [eq z nz,add_sub_cancel_left]
      exact mul_nonneg (bg z).1 (pos z)
    · intro z
      change g z*(ξ z-offset) ≤ w z*R z
      by_cases nz : g z = 0
      · rw [nz,zero_mul]; exact mul_nonneg (bk _).1 (pos z)
      rw [eq z nz,add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_right (le z) (pos z)
    · change _ ≤ M*27.84
      rw [div_le_iff₀ (by norm_num)]
      linarith only [loss,low]
  · norm_num [offset,beta,N,A]
  · refine le_trans (cut.pair_upper cut (g:=fun z => g z*(ξ z-(offset+b))^2) j
      (fun z => mul_nonneg (bg z).1 (sq_nonneg _)) ?_ (mul_nonneg pm (by norm_num : (0:ℝ) ≤ 299.9)) r) ?_
    · intro z
      change g z*(ξ z-(offset+b))^2 ≤ w z*(R z-b)^2
      by_cases nz : g z = 0
      · rw [nz,zero_mul]; exact mul_nonneg (bk _).1 (sq_nonneg _)
      rw [eq z nz,add_sub_add_left_eq_sub]
      exact mul_le_mul_of_nonneg_right (le z) (sq_nonneg _)
    · change _ ≤ M*300
      rw [div_le_iff₀ (by norm_num)]
      linarith only [loss,low]


/-- The nominal accepted product satisfies both daughter moment conditions
of the four-per-second alpha availability theorem. -/
theorem nominal_excess (hT : T ∈ Icc 15 15.01) :
    let μ := (window_filter.cut hT).law
    let g := accepted window (rate accept 52002 (reduced D Tm)) D Tm T
    ∃ m, LaunchExcess (μ.prod μ) g (fun z => alphaMean D Tm T A N z-3500) m := by
  have hc : (52002:ℝ) ∈ Icc 52000 52002 := by norm_num
  obtain ⟨mg,bg,pg,_⟩ := Bosch.moments nominal_mass.hd nominal_mass.ht hT
    accept_gate hc nominal_reduced
  exact daughter_excess hT (rate_continuous accept_gate hc nominal_reduced)
    (rate_bounded accept_gate hc nominal_reduced) (rate_off accept_gate)
    (event_energy accept_gate hc nominal_reduced hT).le mg bg pg.1

theorem nominal_deposit (hT : T ∈ Icc 15 15.01) {q S τ : ℝ}
    {u v : ℝ → Space → ℝ} {W : ℝ → ℝ} :
    let μ := (window_filter.cut hT).law
    let g := accepted window (rate accept 52002 (reduced D Tm)) D Tm T
    Depletion μ μ q S g u v →
    effective μ μ q g u v 0 ≤ 0.043 →
    W 0 = 0 →
    (∀ r ∈ Icc 0 S, HasDerivAt W (spent μ μ q g u v (alphaMean D Tm T A N) r - 4*W r) r) →
    τ ∈ Icc 0 S →
    0.00074*τ ≤ 3500*(∫ r in (0:ℝ)..τ, eventRate μ μ q g u v r) -
      ∫ r in (0:ℝ)..τ, 4*W r := by
  obtain ⟨_,ex⟩ := nominal_excess hT
  intro μ g d hg init ode ht
  exact alpha_availability d ex (daughter_floor (by linarith [hT.1])) hg init ode ht

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
