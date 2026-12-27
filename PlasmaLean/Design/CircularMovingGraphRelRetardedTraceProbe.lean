/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceComparator

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field)
    {φ : Weight}

theorem pulled_probe {y : ℝ → Total} {v : Total} {t : ℝ}
    (d : HasDerivAt (fun s => transport m q pm D H 1 s 0 (y s))
      (transport m q pm D H 1 t 0 v) t)
    (c : ∀ i, ContDiff ℝ 1 (φ i)) (k : ∀ i, HasCompactSupport (φ i)) :
    HasDerivAt (fun s => moment φ s (y s))
      (moment φ t v + moment (stream m q D H φ) t (y t)) t := by
  let U := transport m q pm D H 1
  let a : Test φ := ⟨fun i => (c i).continuous,k⟩
  let b := stream_test m q D H c k pm
  let A := fun s => (probe (a.obs s)).comp (U 0 s).toContinuousLinearMap
  have r := Species.streaming m q pm D H
  have l : Continuous (fun z : ℝ × Total => A z.1 z.2) :=
    a.reg.joint.comp (continuous_fst.prodMk (r.joint.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))))
  obtain ⟨C,h⟩ := b.reg.bound
  have g := probe_derivative m q pm D H _ _ (test_derivative m q pm D H c k) h
    0 t (U t 0 (y t))
  have j := test_product l d g
  simp only [A,U,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,
    transport_trans,transport_self,Test.probe_eq] at j
  have z := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t j
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re,Complex.add_re] using z

theorem Entropy.pulled (b : Entropy) {y : ℝ → Total} {v : Total} {t : ℝ}
    (d : HasDerivAt (fun s => transport m q pm D H 1 s 0 (y s))
      (transport m q pm D H 1 t 0 v) t) :
    HasDerivAt (fun s => transport m q pm D H 1 s 0 (b.lift (y s)))
      (transport m q pm D H 1 t 0 (b.term (y t) v)) t := by
  have eq (s : ℝ) : transport m q pm D H 1 s 0 (b.lift (y s)) =
      b.lift (transport m q pm D H 1 s 0 (y s)) := by
    apply Lp.ext
    filter_upwards [transport_ae m q pm D H 1 s 0 (b.lift (y s)),b.lift_ae
      (transport m q pm D H 1 s 0 (y s)),transport_ae m q pm D H 1 s 0 (y s),
      (Species.preserves m q pm D H 0 s).quasiMeasurePreserving.ae (b.lift_ae (y s))] with z a c l j
    exact a.trans (j.trans ((congrArg b.val l.symm).trans c.symm))
  simp_rw [eq]
  suffices transport m q pm D H 1 t 0 (b.term (y t) v) =
      b.term (transport m q pm D H 1 t 0 (y t)) (transport m q pm D H 1 t 0 v) by
    rw [this]
    exact b.chain d
  apply Lp.ext
  filter_upwards [transport_ae m q pm D H 1 t 0 (b.term (y t) v),
    b.term_ae (transport m q pm D H 1 t 0 (y t)) (transport m q pm D H 1 t 0 v),
    transport_ae m q pm D H 1 t 0 (y t),transport_ae m q pm D H 1 t 0 v,
    (Species.preserves m q pm D H 0 t).quasiMeasurePreserving.ae (b.term_ae (y t) v)]
      with z a c l j o
  exact a.trans (o.trans ((congrArg₂ (fun x r => b.grad x * r) l.symm j.symm).trans c.symm))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
