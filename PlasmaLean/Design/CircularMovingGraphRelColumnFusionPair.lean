/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDaughters
public import PlasmaLean.Design.CircularMovingGraphRelReactionExact

/-! # Six physical reaction slots on a homogeneous packet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
open Kernel Kernel.Local

variable {a : Preparation} {c N t : ℝ} {z : Zone a c N}
    (D : PacketPath 10 z.deuterons) (T : PacketPath 10 z.tritons)
    {P : Reaction.Parameters} {u : Cell} {f f' g : Space → ℝ}

/-- The nominal rate 0.01 tested at density N in both incident slots gives
N times the event rate computed per initial electron at 0.01 N. -/
theorem fusion_count (ht : t ∈ Icc (0:ℝ) 10)
    (d : f =ᵐ[volume] fun x => N * D.f t x)
    (j : f' =ᵐ[volume] fun x => N * T.f t x) (G : Space × Space → ℝ) :
    count volume volume (scaledRate c 0.01 * G) f f' = N * cellTest z t G := by
  have := (z.fuel_rotation ht).1.finite
  have := (z.fuel_rotation ht).2.finite
  have eq : cellTest z t G = count volume volume (scaledRate c (0.01*N) * G) (D.f t) (T.f t) := by
    rw [← count_eq_laws (D.population ht) (T.population ht),D.law ht,T.law ht]
    rfl
  rw [eq,count,count,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae d,
    Measure.quasiMeasurePreserving_snd.ae j] with p hd hj
  simp only [pairDensity,Pi.mul_apply,scaledRate,hd,hj]
  ring

theorem scaled_population {Y : ℝ → Measure Space} (U : PacketPath 10 Y)
    (ht : t ∈ Icc (0:ℝ) 10) (p : 0 ≤ N)
    (h : f =ᵐ[volume] fun x => N * U.f t x) (mf : Measurable f) :
    Population volume f := by
  refine ⟨mf,?_,((U.population ht).finite.const_mul N).congr h.symm⟩
  filter_upwards [h] with x hx
  rw [hx]
  exact mul_nonneg p (U.nonneg _ ht x)

theorem fusion_loss (ht : t ∈ Icc (0:ℝ) 10)
    (d : f =ᵐ[volume] fun x => N * D.f t x)
    (j : f' =ᵐ[volume] fun x => N * T.f t x)
    (cg : Continuous g) (sg : HasCompactSupport g) :
    let X := fun x => removal volume (scaledRate c 0.01) f f' x * g x
    let Y := fun x => removal volume (scaledRate c 0.01 ∘ Prod.swap) f' f x * g x
    Integrable X ∧ Integrable Y ∧
    (∫ x, X x) = N * cellTest z t (fun p => g p.1) ∧
    (∫ x, Y x) = N * cellTest z t (fun p => g p.2) := by
  intro X Y
  obtain ⟨B,bg⟩ := sg.exists_bound_of_continuous cg
  have i := ((D.population ht).finite.const_mul N).congr d.symm
  have o := ((T.population ht).finite.const_mul N).congr j.symm
  have k := scaledRate_bound z.fit 0.01
  refine ⟨(k.removal_integrable i o).mul_bdd cg.aestronglyMeasurable (ae_of_all _ bg),
    (k.flip.removal_integrable o i).mul_bdd cg.aestronglyMeasurable (ae_of_all _ bg),?_,?_⟩
  · have l := (k.test (cg.measurable.comp measurable_fst)
      (fun p => bg p.1)).removal_count i o
    erw [← fusion_count D T ht d j,← l.1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold X
    rw [removal_eq,removal_eq,← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [pairDensity,Pi.mul_apply,Function.comp_apply]
    ring
  have l := (k.test (cg.measurable.comp measurable_snd)
    (fun p => bg p.2)).removal_count i o
  erw [← fusion_count D T ht d j,← l.2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold Y
  rw [removal_eq,removal_eq,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [pairDensity,Pi.mul_apply,Function.comp_apply,Prod.swap_prod_mk]
  ring

theorem fusion_birth {out : Space × Space → Direction → Space} (A : ProductChart out)
    (o : Channel out) (ht : t ∈ Icc (0:ℝ) 10)
    (d : f =ᵐ[volume] fun x => N * D.f t x)
    (j : f' =ᵐ[volume] fun x => N * T.f t x) (mf : Measurable f) (mj : Measurable f')
    (cg : Continuous g) (sg : HasCompactSupport g) :
    Integrable (fun x => A.source c 0.01 f f' x * g x) ∧
    (∫ x, A.source c 0.01 f f' x * g x) = N * cellTest z t (observe out g) := by
  obtain ⟨B,bg⟩ := sg.exists_bound_of_continuous cg
  have p : 0 ≤ N := by linarith [z.density.1]
  have i := scaled_population D ht p d mf
  have l := scaled_population T ht p j mj
  have k := scaledRate_bound z.fit 0.01
  have pos (w) : 0 ≤ scaledRate c 0.01 w := mul_nonneg (by norm_num) (accepted_range z.fit _).1
  constructor
  · exact (A.marginal_integrable (k.meas.mul ((mf.comp measurable_fst).mul
      (mj.comp measurable_snd))) (k.integrable i.finite l.finite)).mul_bdd
      cg.aestronglyMeasurable (ae_of_all _ bg)
  simp_rw [mul_comm (A.source c 0.01 f f' _)]
  rw [A.source_test o z.fit (by norm_num) i l cg.measurable bg,
    k.gain_test pos i l o.continuous cg.measurable bg]
  exact fusion_count D T ht d j _
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
