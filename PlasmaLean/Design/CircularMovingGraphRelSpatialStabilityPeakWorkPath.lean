/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCorridor

/-! # An electric work bound from one translated path and a bulk discrepancy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

variable {ρ M N P R δ d : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {h : ∀ i, Measurable (rate i)} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {K' : Space → ℝ}


def FreeBound (k : MaxwellGroup.Kernel) (u₀ : MaxwellGroup.State) (T D : ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ x : Space, ‖readE (k.observe (MaxwellGroup.free t u₀) x)‖ ≤ D

theorem FreeBound.compare {V : ℝ} (j : FreeBound k u₀ T V) (p : 0 ≤ T)
    (u : History T) (t : MaxwellGroup.Window T) (x y : Space) :
    ‖(E k p u).val t.val x‖ ≤ ‖(E k p u).val t.val (x+y)‖ + (V+V) +
      ‖readE (driven k u u₀ t (x+y) - driven k u u₀ t x)‖ := by
  let a := fun z => readE (k.observe (u t) z)
  let d := fun z => readE (k.observe (MaxwellGroup.free t.val u₀) z)
  change ‖readE (k.observe (u (projIcc 0 T p t.val)) x)‖ ≤
    ‖readE (k.observe (u (projIcc 0 T p t.val)) (x+y))‖ + _ + _
  simp only [projIcc_val,driven,field_sub,Pi.sub_apply,map_sub]
  change ‖a x‖ ≤ ‖a (x+y)‖ + (V+V) + ‖a (x+y) - d (x+y) - (a x - d x)‖
  have h := (norm_sub_le (d x) (d (x+y))).trans
    (add_le_add (j _ t.property x) (j _ t.property (x+y)))
  have g := (norm_add_le (a (x+y)) (d x - d (x+y))).trans (add_le_add le_rfl h)
  refine le_trans ?_ (add_le_add g le_rfl)
  refine le_trans ?_ (norm_sub_le (a (x+y) + (d x - d (x+y))) (a (x+y) - d (x+y) - (a x - d x)))
  exact le_of_eq (by congr 1; abel)

theorem compare_cost {V Z W τ : ℝ} (j : FreeBound k u₀ T V) (le : τ ≤ T) (pt : 0 ≤ τ)
    (p : 0 ≤ T) (u : History T) (γ : ℝ → Space) (cont : Continuous γ) (y : Space)
    (i : IntegrableOn (fun t => spread (doubled k (γ t)) F t) (Ioc (0:ℝ) τ))
    (l : W * (∫ t in Ioc (0:ℝ) τ, spread (doubled k (γ t)) F t) ≤ 1)
    (b : ∀ t : MaxwellGroup.Window T, t.val ≤ τ →
      ‖readE (driven k u u₀ t (γ t.val+y) - driven k u u₀ t (γ t.val))‖ ≤
      Z + W * spread (doubled k (γ t.val)) F t.val) :
    PathCap.cost (E k p u) τ γ ≤ PathCap.cost (E k p u) τ (fun t => γ t+y) +
      τ * (V+V+Z) + 1 := by
  let d := fun t => ‖(E k p u).val t (γ t+y)‖
  have c : Continuous d :=
    ((E k p u).cont.comp (continuous_id.prodMk (cont.add continuous_const))).norm
  have e := (c.intervalIntegrable (μ:=volume) 0 τ).1
  have h : IntegrableOn (fun _ => V+V+Z) (Ioc (0:ℝ) τ) := integrableOn_const measure_Ioc_lt_top.ne
  have a := i.const_mul W
  rw [PathCap.cost,PathCap.cost,intervalIntegral.integral_of_le pt,intervalIntegral.integral_of_le pt]
  have o : Continuous (fun t => ‖(E k p u).val t (γ t)‖) :=
    ((E k p u).cont.comp (continuous_id.prodMk cont)).norm
  refine (integral_mono_ae (o.intervalIntegrable 0 τ).1 ((e.add h).add a) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have t₀ : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.trans le⟩
    refine (j.compare p u ⟨t,t₀⟩ (γ t) y).trans ?_
    exact (add_le_add le_rfl (b ⟨t,t₀⟩ ht.2)).trans_eq (by simp only [Pi.add_apply,d]; ring)
  rw [integral_add' (e.add h) a,integral_add' e h,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc,sub_zero,max_eq_left pt,integral_const_mul]
  exact add_le_add le_rfl l

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
