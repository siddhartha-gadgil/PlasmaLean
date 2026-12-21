/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellCompact
public import PlasmaLean.Design.CircularShellDisplacement

/-! # Control of displacement in physical distance -/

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

theorem embedded_bound {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    {κ : ℝ} (pk : 0 < κ) : PairBound (range (torusMap R z)) (torusMap R z) κ
      (range (torusMap R z) ×ˢ range (torusMap R z)) := by
  let K := torusMap R z
  let S := range K
  apply uniform_pair emb.periodicTorus.isCompact_range_torusMap
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  by_cases eq : x = y
  · subst y
    obtain ⟨p,rfl⟩ := (show x ∈ S from hx)
    obtain ⟨L,pl,U,hu,bd⟩ := patch_bound emb.toPeriodicC2Torus.contDiff_torusMap (emb.immersion p)
    have h : K '' U ∈ 𝓝[S] (K p) :=
      mem_nhdsWithin_iff_eventually.mpr (emb.patch hu)
    refine ⟨(K '' U) ×ˢ (K '' U),?_,κ/L,by positivity,?_⟩
    · rw [nhdsWithin_prod_eq]
      exact prod_mem_prod h h
    rintro f hf ⟨_,_⟩ ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
    refine (hf.2 a b).trans ?_
    exact (mul_le_mul_of_nonneg_left (bd a ha b hb) (show 0 ≤ κ/L by positivity)).trans_eq
      (by change κ/L*(L*dist (K a) (K b)) = κ*dist (K a) (K b); field_simp)
  have pd := dist_pos.mpr eq
  let U := {q : Space × Space | dist x y / 2 < dist q.1 q.2}
  have hu : U ∈ 𝓝 (x,y) := (isOpen_lt continuous_const
    (continuous_fst.dist continuous_snd)).mem_nhds (half_lt_self pd)
  refine ⟨U ∩ (S ×ˢ S),inter_mem (mem_nhdsWithin_of_mem_nhds hu) self_mem_nhdsWithin,κ*(dist x y/2)/2,by positivity,?_⟩
  rintro f hf ⟨u,v⟩ ⟨lt,mu,mv⟩
  change dist x y/2 < dist u v at lt
  change dist (f u) (f v) ≤ κ*dist u v
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hf.1 u mu,hf.1 v mv,mul_lt_mul_of_pos_left lt pk])

end Persist

end PlasmaLean.Circular.Construction.Flow
