/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRadial
public import PlasmaLean.Design.CircularMovingGraphRelProductSupport


/-! # Rotational symmetry of emitted and stored products -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {θ c q t : ℝ} {u v : ℝ → Space → ℝ}
    (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01)
    (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)
    (s : Stocks (rates hc ht d))



variable (e : Space ≃ₗᵢ[ℝ] Space)

theorem rotate_cloud {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {b : Z → ℝ} {out : Z → Space} {f : Z → Z}
    (mf : MeasurePreserving f μ μ) (m : Measurable out) (mb : Measurable b)
    (h : ∀ z, out (f z) = e (out z)) (w : ∀ z, b (f z) = b z) :
    MeasurePreserving e (Emitter.cloud μ out b) (Emitter.cloud μ out b) := by
  have hb : Measure.map f (μ.withDensity fun z => ENNReal.ofReal (b z)) =
      μ.withDensity fun z => ENNReal.ofReal (b z) := by
    ext s a
    rw [Measure.map_apply mf.measurable a,withDensity_apply _ (mf.measurable a),
      withDensity_apply _ a]
    have eq := setLIntegral_map (μ := μ) a mb.ennreal_ofReal mf.measurable
    simp only [mf.map_eq,w] at eq
    exact eq.symm
  refine ⟨e.continuous.measurable,?_⟩
  unfold Emitter.cloud
  rw [Measure.map_map e.continuous.measurable m,
    show (⇑e ∘ out) = out ∘ f from funext fun z => (h z).symm,
    ← Measure.map_map m mf.measurable,hb]

def turn := Prod.map (rotatePair e) (onDirections e)

theorem turns : MeasurePreserving (turn e) (trials ht) (trials ht) :=
  ((law_rotate e ht).prod (law_rotate e ht)).prod (isotropic_preserving e)

theorem turn_alpha (z : Draw) :
    outAlpha θ (turn e z).1 (turn e z).2 = e (outAlpha θ z.1 z.2) := by
  change outAlpha θ (rotatePair e z.1) (onDirections e z.2) = _
  simp only [outAlpha,momenta_rotate,labW_rotate]
  rw [← boost_rotate,map_smul]
  rfl

theorem turn_neutron (z : Draw) :
    outNeutron θ (turn e z).1 (turn e z).2 = e (outNeutron θ z.1 z.2) := by
  change outNeutron θ (rotatePair e z.1) (onDirections e z.2) = _
  simp only [outNeutron,momenta_rotate,labW_rotate]
  rw [← boost_rotate,map_neg,map_smul]
  rfl

include d

theorem weight_rotate (t : ℝ) (z : Draw) :
    birthWeight c θ q u v t (turn e z) = birthWeight c θ q u v t z := by
  obtain ⟨a,b⟩ := survivor_rotate ht d (watch_mem t) e
  unfold birthWeight events
  rw [show (turn e z).1 = rotatePair e z.1 from rfl,kernel_rotate]
  simp only [rotatePair,a,b]

theorem pop_rotate {out : Draw → Space} (m : Measurable out)
    (h : ∀ z, out (turn e z) = e (out z)) (a t : ℝ) :
    MeasurePreserving e (population ht c q u v out a t) (population ht c q u v out a t) := by
  exact rotate_cloud e ((MeasurePreserving.id _).prod (turns ht e))
    (m.comp measurable_snd) (weight_measurable ht d a t) (fun z => h z.2)
    (fun z => congrArg (fun x => Real.exp (a*(z.1-t))*x) (weight_rotate ht d e _ _))

theorem product_radial (t : ℝ) :
    MeasurePreserving e (alphaPop ht c q u v t) (alphaPop ht c q u v t) ∧
    MeasurePreserving e (neutronPop ht c q u v t) (neutronPop ht c q u v t) :=
  ⟨pop_rotate ht d e (outAlpha_measurable θ) (turn_alpha e) 3 t,
    pop_rotate ht d e (outNeutron_measurable θ) (turn_neutron e) 0 t⟩

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
