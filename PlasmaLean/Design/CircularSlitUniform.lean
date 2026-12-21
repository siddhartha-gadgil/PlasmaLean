/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitRoot


/-! # Uniform continuity of the discriminant on bounded momentum slabs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

namespace ComplexMetric

open Set Real

theorem uniform_disc {f : ComplexMetric} {g : MetricData} (ext : f.Extends g)
    (reg : g.Regular) (per : f.Periodic) (B : ℝ) :
    UniformContinuousOn (Function.uncurry (g.disc 0)) {w : Phase | |w.2| ≤ B+1} := by
  let F := Function.uncurry (g.disc 0)
  have cf : Continuous F := by
    have det := (reg.ca.mul reg.cc).sub (reg.cb.pow 2)
    exact ((reg.cc.comp continuous_fst).mul
      ((reg.ce.comp continuous_fst).add continuous_const)).sub
      ((det.comp continuous_fst).mul (continuous_snd.pow 2))
  have shift (m n : ℤ) (w : Phase) :
      F (w - ((m • (2*π),n • (2*π)),0)) = F w := by
    have aux (a : Angular) (b : Label) (mem : a ∈ ({f.a,f.b,f.c,f.e} : Set Angular))
        (eq : ∀ z, a (embedPoint z) = (b z : ℂ)) :
        b (w.1 - (m • (2*π),n • (2*π))) = b w.1 := by
      have pa (y : ℝ) : Function.Periodic (fun x => b (x,y)) (2*π) := by
        intro x
        apply Complex.ofReal_injective
        rw [← eq,← eq]
        simpa [embedPoint] using (per.per a mem x y).1
      have pu (x : ℝ) : Function.Periodic (fun y => b (x,y)) (2*π) := by
        intro y
        apply Complex.ofReal_injective
        rw [← eq,← eq]
        simpa [embedPoint] using (per.per a mem x y).2
      exact (((pu _).zsmul n).sub_eq w.1.2).trans (((pa _).zsmul m).sub_eq w.1.1)
    have a := aux f.a g.a (by simp) (fun z => (ext z).1)
    have b := aux f.b g.b (by simp) (fun z => (ext z).2.1)
    have c := aux f.c g.c (by simp) (fun z => (ext z).2.2.1)
    have e := aux f.e g.e (by simp) (fun z => (ext z).2.2.2)
    simp only [F,Function.uncurry,MetricData.disc,MetricData.level,MetricData.det,
      Prod.fst_sub,Prod.snd_sub,sub_zero,a,b,c,e]
  let K := Icc (-1:ℝ) (2*π+1)
  have cp : IsCompact ((K ×ˢ K) ×ˢ Icc (-(B+1)) (B+1)) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨δ,pd,bd⟩ := Metric.uniformContinuousOn_iff.mp
    (cp.uniformContinuousOn_of_continuous cf.continuousOn) ε hε
  refine ⟨min 1 δ,lt_min one_pos pd,?_⟩
  intro x hx y hy h
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x.1.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x.1.2 0
  rw [zero_add] at hm hn
  let v : Phase := ((m • (2*π),n • (2*π)),0)
  have inK (a b : ℝ) (ha : a ∈ Ico 0 (2*π)) (d : dist a b < 1) : b ∈ K := by
    rw [Real.dist_eq,abs_lt] at d
    exact ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have box (z : Phase) (hz : |z.2| ≤ B+1) (d : dist x z < 1) :
      z-v ∈ (K ×ˢ K) ×ˢ Icc (-(B+1)) (B+1) := by
    rw [← dist_sub_right x z v,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at d
    exact ⟨⟨inK _ _ hm d.1.1,inK _ _ hn d.1.2⟩,by simpa [v] using abs_le.mp hz⟩
  have d := lt_min_iff.mp h
  have res := bd (x-v) (box x hx (by simp)) (y-v) (box y hy d.1) (by
    rw [dist_sub_right]; exact d.2)
  unfold v at res
  rw [shift,shift] at res
  exact res

end ComplexMetric

end PlasmaLean.Circular.CoilControl.Newton
