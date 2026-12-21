/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.FilamentSmooth

/-! # Smooth parameter integrals and their directional derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a b : ℝ} {x : E} {f : E × ℝ → Space} {V : Set (E × ℝ)}

/-- Introduce a dummy coordinate and integrate along its negative axis. -/
theorem param_smooth (op : IsOpen V) (cf : ContDiffOn ℝ ∞ f V)
    (mem : ∀ t ∈ uIcc a b, (x,t) ∈ V) :
    ContDiffAt ℝ ∞ (fun z => ∫ t in a..b, f (z,t)) x := by
  let c := fun t : ℝ => ((0 : E), -t)
  let A := fun _ : ℝ => ContinuousLinearMap.id ℝ Space
  obtain ⟨U,_,ou,_,inc,hts,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := ((x,(0:ℝ)) : E × ℝ))) (isCompact_uIcc (a := a) (b := b))
    (op.preimage (show Continuous (fun z : (E × ℝ) × ℝ => z.1 - c z.2) by unfold c; fun_prop))
    (by
      rintro ⟨p,t⟩ ⟨hp,ht⟩
      obtain rfl := mem_singleton_iff.mp hp
      simpa [c,Prod.mk_sub_mk] using mem t ht)
  have s := contDiffOn_intervalIntegral_comp_sub (a := a) (b := b) (A := A) (c := c)
    f op cf (by unfold c; fun_prop) continuousOn_const ou
    (fun z hz t ht => sub (show (z,t) ∈ _ from ⟨hz,hts ht⟩))
  have j : ContDiffAt ℝ ∞ (fun z : E => (z,(0:ℝ))) x := by fun_prop
  simpa [Function.comp_def,A,c,Prod.mk_sub_mk] using
    (s.contDiffAt (ou.mem_nhds (inc (mem_singleton _)))).comp x j

theorem param_deriv {G : ℝ × ℝ → Space} {U : Set (ℝ × ℝ)} {r : ℝ}
    (op : IsOpen U) (cf : ContDiffOn ℝ ∞ G U)
    (mem : ∀ t ∈ uIcc a b, (r,t) ∈ U) {d : ℝ → Space}
    (hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s => G (s,t)) (d t) r) :
    HasDerivAt (fun s => ∫ t in a..b, G (s,t)) (∫ t in a..b, d t) r := by
  let c := fun t : ℝ => ((0 : ℝ), -t)
  let A := fun _ : ℝ => ContinuousLinearMap.id ℝ Space
  have h : ∀ t ∈ uIcc a b, (r,0) - c t ∈ U := fun t ht => by
    simpa [c,Prod.mk_sub_mk] using mem t ht
  have df := hasFDerivAt_intervalIntegral_comp_sub G op (cf.of_le (by simp))
    (c := c) (by unfold c; fun_prop) (A := A) continuousOn_const h
  have j : HasDerivAt (fun s : ℝ => (s,(0:ℝ))) (1,0) r :=
    (hasDerivAt_id' r).prodMk (hasDerivAt_const _ _)
  have e := df.comp_hasDerivAt r j
  let D := fun t => fderiv ℝ G (r,t)
  have ct : ContinuousOn D (uIcc a b) :=
    (cf.continuousOn_fderiv_of_isOpen op (by simp)).comp
      (continuousOn_const.prodMk continuousOn_id) (fun t ht => mem t ht)
  have val : (∫ t in a..b, D t) (1,0) = ∫ t in a..b, d t := by
    let ev := ContinuousLinearMap.apply ℝ Space ((1,0) : ℝ × ℝ)
    change ev (∫ t in a..b, D t) = _
    rw [← ev.intervalIntegral_comp_comm ct.intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro t ht
    have hG := ((cf.contDiffAt (op.mem_nhds (mem t ht))).differentiableAt (by simp))
    have p : HasDerivAt (fun s : ℝ => (s,t)) (1,0) r :=
      (hasDerivAt_id' r).prodMk (hasDerivAt_const r t)
    have dg := hG.hasFDerivAt.comp_hasDerivAt r p
    exact dg.unique (hd t ht)
  rw [← val]
  simpa [A,c,D,Function.comp_def,Prod.mk_sub_mk] using e

end PlasmaLean.Circular.CoilControl
