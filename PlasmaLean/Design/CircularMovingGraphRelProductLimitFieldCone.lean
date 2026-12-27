/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitAbsolute
public import PlasmaLean.Design.CircularMovingGraphRelCapDynamics

/-! # Uniqueness on a backward enlargement for the driven Maxwell equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

open Sample

namespace FieldData

variable {A A' S L r r' t : ℝ} {m q : Fin 6 → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {Y : Space → MaxwellGroup.Fiber} {b b' : Space}
    {V V' : MaxwellGroup.State} {J J' : ℝ → MaxwellGroup.State}

/-- Equality of localized Maxwell states means almost everywhere
equality on the observation ball. -/
theorem local_ae (h : localization b r (V - V') = 0) :
    ∀ᵐ x, x ∈ ball b r → V x = V' x := by
  rw [map_sub,sub_eq_zero] at h
  change localize b r V = localize b r V' at h
  filter_upwards [localized b r V,localized b r V'] with x l k y
  rw [h,k,indicator_of_mem y,indicator_of_mem y] at l
  exact l.symm

/-- Domain of dependence for L² representatives with L¹-in-time forcing.
Coincidence on one backward enlargement suffices at every time. -/
theorem cone_agree (a : t ∈ Icc 0 A)
    (j : IntegrableOn J (Ioc 0 A)) (j' : IntegrableOn J' (Ioc 0 A))
    (v : ∀ᵐ x, x ∈ ball b (r+A) → V x = V' x)
    (h : ∀ᵐ s ∂volume.restrict (Ioc 0 A), ∀ᵐ x, x ∈ ball b (r+A) → J s x = J' s x) :
    ∀ᵐ x, x ∈ ball b r → forced V (fun s => -J s) t x = forced V' (fun s => -J' s) t x := by
  have p := a.1.trans a.2
  have i : IntervalIntegrable (fun s => -J s) volume 0 A :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr j.neg
  have i' : IntervalIntegrable (fun s => -J' s) volume 0 A :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr j'.neg
  have u := local_stability (u := V) (v := V') b r a i i'
  have k : (∫ s in Ioc 0 A, ‖localization b (r+A) (-J s - -J' s)‖) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h] with s l
    rw [show -J s - -J' s = -(J s - J' s) by abel,map_neg,local_eq l,neg_zero,norm_zero]
    rfl
  rw [local_eq v,norm_zero,intervalIntegral.integral_of_le p,k,zero_add] at u
  exact local_ae (norm_le_zero_iff.mp u)

/-- Compare with any field defined on a larger region or globally, driven
by the same physical current on the backward enlargement. -/
theorem replace (d : FieldData m q A L g Y b r V J)
    (a : t ∈ Icc 0 A) (j : IntegrableOn J' (Ioc 0 A))
    (v : ∀ᵐ x, x ∈ ball b (r+A) → V' x = Y x)
    (h : ∀ᵐ s ∂volume.restrict (Ioc 0 A), ∀ᵐ x,
      x ∈ ball b (r+A) → J' s x = sourceMoment m q L g s x) :
    ∀ᵐ x, x ∈ ball b r → forced V (fun s => -J s) t x = forced V' (fun s => -J' s) t x := by
  apply cone_agree a d.timeInt j
  · filter_upwards [d.launch,v] with x e k l
    exact (e (ball_subset_ball (by linarith) l)).trans (k l).symm
  filter_upwards [d.current,h] with s e u
  filter_upwards [e,u] with x k y l
  rw [k,indicator_of_mem (ball_subset_ball (by linarith) l),y l]

/-- Uniqueness of the physical field on the entire observation ball
for each time, including the endpoints. -/
theorem unique (d : FieldData m q A L g Y b r V J)
    (d' : FieldData m q A L g Y b r V' J') (a : t ∈ Icc 0 A) :
    ∀ᵐ x, x ∈ ball b r → forced V (fun s => -J s) t x = forced V' (fun s => -J' s) t x := by
  apply d.replace a d'.timeInt
  · exact d'.launch.mono fun _ k l => k (ball_subset_ball (by linarith) l)
  filter_upwards [d'.current] with s u
  filter_upwards [u] with x k l
  rw [k,indicator_of_mem (ball_subset_ball (by linarith) l)]

end FieldData

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
