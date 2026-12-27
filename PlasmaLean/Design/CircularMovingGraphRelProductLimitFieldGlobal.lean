/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitFieldCurrent

/-! # One global Maxwell current on a finite winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

open Sample

open FieldData

namespace LocalDynamics

variable {A S L r t : ℝ} {m q : Fin 6 → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {Y : Space → MaxwellGroup.Fiber} {b : Space}
    {V V' : MaxwellGroup.State} {J J' : ℝ → MaxwellGroup.State}
    {s : Sensors} {B : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {H : Space → Space} {φ : Weight} {G : Species.Phase → ℝ}

variable (h : LocalDynamics s B P m q rate S L g G Y H)
    (pm : ∀ i, 0 < m i) (ps : 0 < S)

include h pm ps

/-- One current on a bounded observation ball throughout the limiting
interval. The bound in L² is independent of time. -/
theorem current_ball (b : Space) (pr : 0 < r) :
    ∃ J : ℝ → MaxwellGroup.State, Integrable J ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 S), ⇑(J t) =ᵐ[volume]
        (ball b r).indicator (sourceMoment m q L g t)) ∧
      ∀ᵐ t, ‖J t‖ ≤ ‖Current.bound b r (CapLocal.ceiling q s.v.M L)‖ := by
  have v (A : ℝ) (a : A ∈ Ioo 0 S) :
      ∃ U : ℝ → MaxwellGroup.State, IntegrableOn U (Ioc 0 A) ∧
        ∀ᵐ t ∂volume.restrict (Ioc 0 A), ⇑(U t) =ᵐ[volume]
          (ball b r).indicator (sourceMoment m q L g t) := by
    obtain ⟨V,K,d,_⟩ := h.balance A a b r pr
    refine ⟨fun t => localization b r (K t),(localization b r).integrable_comp d.timeInt,?_⟩
    filter_upwards [d.current] with t y
    filter_upwards [y,localized b r (K t)] with x j l
    change localize b r (K t) x = _
    rw [l]
    by_cases u : x ∈ ball b r
    · rw [indicator_of_mem u,j,indicator_of_mem (ball_subset_ball (by linarith [a.1]) u),
        indicator_of_mem u]
    rw [indicator_of_notMem u,indicator_of_notMem u]
  obtain ⟨J,j,k⟩ := current_patch ps v
  let C := CapLocal.ceiling q s.v.M L
  let B₀ := Current.bound b r C
  have ub : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ‖J t‖ ≤ ‖B₀‖ := by
    filter_upwards [k,h.current_ceiling pm] with t y l
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [y,l,show ⇑B₀ =ᵐ[volume] (ball b r).indicator (fun _ => |C|+1)
      from indicatorConstLp_coeFn] with x e m f
    rw [e,f]
    by_cases i : x ∈ ball b r
    · rw [indicator_of_mem i,indicator_of_mem i,Real.norm_of_nonneg (by positivity)]
      exact m.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    rw [indicator_of_notMem i,indicator_of_notMem i,norm_zero,norm_zero]
  have a : IntegrableOn J (Ioc 0 S) :=
    (integrableOn_const measure_Ioc_lt_top.ne).mono' j ub
  refine ⟨_,a.integrable_indicator measurableSet_Ioc,?_,?_⟩
  · filter_upwards [k,ae_restrict_mem measurableSet_Ioc] with t y l
    rwa [indicator_of_mem l]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp ub] with t y
  by_cases i : t ∈ Ioc 0 S
  · rw [indicator_of_mem i]
    exact y i
  rw [indicator_of_notMem i,norm_zero]
  exact norm_nonneg _

/-- Bounded spatial support converts a single sufficiently large
observation current into the physical current on the entire device. -/
theorem global_current {R : ℝ}
    (off : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x,
      x ∉ closedBall 0 R → cellsOf L g (WithLp.toLp 2 (t,x)) = 0) :
    ∃ J : ℝ → MaxwellGroup.State, Integrable J ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 S), ⇑(J t) =ᵐ[volume] sourceMoment m q L g t := by
  obtain ⟨J,j,l,_⟩ := h.current_ball pm ps 0 (show 0 < |R|+1 by positivity)
  refine ⟨J,j,?_⟩
  filter_upwards [l,off] with t y e
  filter_upwards [y,e] with x d f
  rw [d]
  by_cases i : x ∈ ball (0:Space) (|R|+1)
  · rw [indicator_of_mem i]
  rw [indicator_of_notMem i,sourceMoment,
    f (fun a => i (closedBall_subset_ball (by linarith [le_abs_self R]) a))]
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y u
  rw [u,Pi.zero_apply,zero_smul]
  rfl

end LocalDynamics

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
