/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFlightCone
public import PlasmaLean.Design.CircularMovingGraphWaveZoneTransport

/-! # Volume-preserving relativistic transport with a species coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

abbrev Momentum := Fin 6 × Space
abbrev Phase := Space × Momentum
abbrev μ := (Measure.count : Measure (Fin 6)).prod (volume : Measure Space)
abbrev ν := (volume : Measure Space).prod μ

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (E B : Field)

def run (s t : ℝ) (z : Phase) : Phase :=
  let y := (lorentz (q z.2.1) E B (pm z.2.1)).run s t (z.1,z.2.2)
  (y.1,z.2.1,y.2)

theorem joint : Continuous (fun w : ℝ × ℝ × Phase => run m q pm E B w.1 w.2.1 w.2.2) := by
  let g := fun i : Fin 6 => fun w : ℝ × ℝ × Phase =>
    (lorentz (q i) E B (pm i)).run w.1 w.2.1 (w.2.2.1,w.2.2.2.2)
  have c (i : Fin 6) : Continuous (g i) :=
    (lorentz (q i) E B (pm i)).smooth.continuous.comp
      (show Continuous (fun w : ℝ × ℝ × Phase =>
        (w.1,(w.2.2.1,w.2.2.2.2),w.2.1)) by fun_prop)
  have a : Continuous (fun w : ℝ × ℝ × Phase => g w.2.2.2.1 w) := by
    rw [continuous_iff_continuousAt]
    intro w
    have h : Continuous (fun w : ℝ × ℝ × Phase => w.2.2.2.1) := by fun_prop
    exact (c w.2.2.2.1).continuousAt.congr
      ((h.continuousAt.eventually (isOpen_discrete {_} |>.mem_nhds rfl)).mono
        fun y e => by simp only [show y.2.2.2.1 = w.2.2.2.1 from e])
  exact a.fst.prodMk ((by fun_prop : Continuous (fun w : ℝ × ℝ × Phase => w.2.2.2.1)).prodMk a.snd)

theorem preserves (s t : ℝ) : MeasurePreserving (run m q pm E B s t) ν ν := by
  let a := (volume : Measure Space)
  let b := (Measure.count : Measure (Fin 6))
  have rearrange : MeasurePreserving (fun z : Phase => (z.2.1,z.1,z.2.2)) ν (b.prod (a.prod a)) :=
    (measurePreserving_prodAssoc b a a).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id a)).comp
        ((measurePreserving_prodAssoc a b a).symm MeasurableEquiv.prodAssoc))
  have back : MeasurePreserving (fun z : Fin 6 × Point => (z.2.1,z.1,z.2.2)) (b.prod (a.prod a)) ν :=
    (measurePreserving_prodAssoc a b a).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id a)).comp
        ((measurePreserving_prodAssoc b a a).symm MeasurableEquiv.prodAssoc))
  let g := fun i : Fin 6 => (lorentz (q i) E B (pm i)).run s t
  have mg : Measurable (Function.uncurry g) := by
    have c := (joint m q pm E B).comp
      (show Continuous (fun z : Fin 6 × Point => (s,t,z.2.1,z.1,z.2.2)) by fun_prop)
    exact (c.fst.prodMk c.snd.snd).measurable
  exact back.comp (((MeasurePreserving.id b).skew_product mg
    (Eventually.of_forall fun i => ((lorentz (q i) E B (pm i)).preserves (a.prod a) s t).map_eq)).comp
    rearrange)

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

def transport (s t : ℝ) : Lp ℝ p ν →ₗᵢ[ℝ] Lp ℝ p ν :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (preserves m q pm E B t s)

theorem transport_ae (s t : ℝ) (f : Lp ℝ p ν) :
    ⇑(transport m q pm E B p s t f) =ᵐ[ν] f ∘ run m q pm E B t s :=
  Lp.coeFn_compMeasurePreserving f (preserves m q pm E B t s)

@[simp] theorem transport_self (s : ℝ) (f : Lp ℝ p ν) : transport m q pm E B p s s f = f := by
  apply Lp.ext
  exact (transport_ae m q pm E B p s s f).trans
    (Eventually.of_forall fun z => by simp [run])

@[simp] theorem transport_trans (r s t : ℝ) (f : Lp ℝ p ν) :
    transport m q pm E B p s t (transport m q pm E B p r s f) =
      transport m q pm E B p r t f := by
  apply Lp.ext
  filter_upwards [transport_ae m q pm E B p s t (transport m q pm E B p r s f),
    transport_ae m q pm E B p r t f,
    (preserves m q pm E B t s).quasiMeasurePreserving.ae (transport_ae m q pm E B p r s f)]
    with z a b c
  simp only [a,b,Function.comp_apply,c]
  simp only [run,Prod.mk.eta,Driver.compose]

theorem travels (s t : ℝ) (h : s ≤ t) :
    WaveZone.Travels (transport m q pm E B 2 s t) (t-s) := by
  refine ⟨run m q pm E B t s,transport_ae m q pm E B 2 s t,
    Eventually.of_forall fun z => ?_,preserves m q pm E B t s⟩
  rw [dist_eq_norm]
  simpa only [run,abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr h)] using
    light (q z.2.1) E B (pm z.2.1) t s (z.1,z.2.2)

theorem regular : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν

theorem transport_continuous (hp : p ≠ ⊤) :
    Continuous (fun w : ℝ × ℝ × Lp ℝ p ν => transport m q pm E B p w.1 w.2.1 w.2.2) := by
  let hreg := regular
  let g := fun w : ℝ × ℝ × Lp ℝ p ν =>
    (⟨run m q pm E B w.2.1 w.1,(joint m q pm E B).comp (show Continuous
      (fun z : Phase => (w.2.1,w.1,z)) by fun_prop)⟩ : C(Phase,Phase))
  have cg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    ((joint m q pm E B).comp (show Continuous (fun w : (ℝ × ℝ × Lp ℝ p ν) × Phase =>
      (w.1.2.1,w.1.1,w.2)) by fun_prop))
  exact (continuous_snd.comp continuous_snd).compMeasurePreservingLp cg
    (fun w => preserves m q pm E B w.2.1 w.1) hp
