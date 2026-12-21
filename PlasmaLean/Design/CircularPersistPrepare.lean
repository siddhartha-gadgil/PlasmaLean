/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistPrepared
public import PlasmaLean.Design.CircularPersistStay
public import PlasmaLean.Design.CircularPersistShear

/-! # Preparing the analytic central graph for a change of rotation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open RotationSeries

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {Y : ℝ → Plane} {X : ℂ → Angles} {Ω : ℝ}
  {H I : ℝ → ℝ} {σ c : ℝ}

theorem prepare_graph (op : IsOpen S)
    (per : Function.Periodic (fun y => y ∈ S) ((2*π,0):Plane))
    (atT : AnalyticOnNhd ℝ T S) (area : Preserves S T ρ)
    (degree : ∀ y, T (y+((2*π,0):Plane)) = T y + ((2*π,0):Plane))
    (a : AnalyticOnNhd ℝ (fun t => (H t,I t)) univ)
    (deg : ∀ t, (H (t+2*π),I (t+2*π)) = (H t,I t) + ((2*π,0):Plane))
    (ins : ∀ t, (H t,I t) ∈ S) (rot : ∀ t, T (H t,I t) = (H (t+Ω),I (t+Ω)))
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3)
    (sg : |σ| = 1) (pc : 0 < c)
    (vert : ∀ x ∈ S, c < σ * deriv (fun t => (T (x.1,t)).1) x.2) :
    PreparedGraph S T ρ H I Ω := by
  obtain ⟨P,q,h⟩ := hol_patch op atT degree area
  obtain ⟨X,re,C,pC,lip,start⟩ := start_trial h a deg ins rot
  obtain ⟨δ,pδ,inside⟩ := stay op per a.continuous deg ins
  obtain ⟨N,high⟩ := height_bound (I := I) (fun u _ => analyticAt_snd.comp (a u trivial))
    (fun u => by simpa using congrArg Prod.snd (deg u))
  refine ⟨P,q,X,h,re,?_⟩
  intro γ pg
  obtain ⟨M,J,R,hm,pR,sm,tube⟩ := trial_bounds h a deg ins rot low high lip pg
  obtain ⟨K,step⟩ := shear (I := I) h area low sg pc vert pg hm
  let d := min R δ
  have pd : 0 < d := lt_min pR pδ
  have dr : d ≤ R := min_le_left _ _
  have dd : d ≤ δ := min_le_right _ _
  obtain ⟨w,pw,hol,first⟩ := start _ (half_pos pd)
  have pm := zero_lt_one.trans_le hm
  let L := max C (C*(2*M^4)/γ)
  have cl : C ≤ L := le_max_left _ _
  refine ⟨M,K,J,R,d,w,L,hm,pR,pd,dr.trans sm,pw,pC.trans_le cl,hol,?_,?_⟩
  · intro ω e he
    apply first
    rw [le_div_iff₀ (by positivity : 0 < 2*M^4)]
    have k := (mul_le_mul_of_nonneg_right (show C*(2*M^4)/γ ≤ L from le_max_right _ _)
      (abs_nonneg (ω-Ω))).trans he
    rw [div_mul_eq_mul_div,div_le_iff₀ pg] at k
    linarith
  intro Y ω v e pv le trial
  have ne := ((mul_le_mul_of_nonneg_right cl (abs_nonneg (ω-Ω))).trans le).trans dr
  exact step Y ω v d e J R pv (dr.trans sm) (inside pv dd trial) trial
    (tube Y ω v e ne (trial.weaken dr))

end Persist

end PlasmaLean.Circular.Construction.Flow
