/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageTarget

/-! # A bounded replacement for the corrected level test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal

variable {a : ℝ}
/-- Linearize sin(a t) at the spatial level h. Keeping the correction
linear retains exactly the first spherical harmonic in momentum. -/
def wave (y : SI.System W) (i : Fin 4) (h : Space → ℝ) (a : ℝ) (u : Jet Phase) :=
  scalar i (fun x => Real.sin (a*h x)) +
    gate y i (fun x => a*Real.cos (a*h x)) (u - scalar i h)

theorem wave_mem (p : ContDiff ℝ ∞ h) (j : u ∈ tests y i) :
    wave y i h a u ∈ tests y i := by
  refine (tests y i).add_mem (scalar_mem _ _ ?_)
    (gate_mem ((tests y i).sub_mem j (scalar_mem _ _ p)) ?_) <;> fun_prop

theorem wave_value (s : Phase) :
    (wave y i h a u).1 s = Real.sin (a*h s.2.1) +
      a * Real.cos (a*h s.2.1) * (u.1 s - h s.2.1) := rfl

theorem wave_action (p : ContDiff ℝ ∞ h) (s : Phase) :
    (wave y i h a u).2.1 s = a * Real.cos (a*h s.2.1) * u.2.1 s -
      a^2 * Real.sin (a*h s.2.1) * (u.1 s - h s.2.1) *
        fderiv ℝ h s.2.1 (SI.speed i s.2.2) := by
  have m := ((p.differentiable (by simp) s.2.1).hasFDerivAt.const_mul a)
  have ev (b : ℝ) (f : Space →L[ℝ] ℝ) (x : Space) : (b • f) x = b * f x := rfl
  simp only [wave,Prod.snd_add,Prod.fst_add,Pi.add_apply,gate_drift,flow,
    Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,scalar,m.sin.fderiv,(m.cos.const_mul a).fderiv,
    ev]
  ring

theorem gate_off (h : Space → ℝ) (u : Jet Phase) {s : Phase}
    (j : s.2.1 ∉ tsupport h) :
    (gate y i h u).1 s = 0 ∧ (gate y i h u).2.1 s = 0 := by
  have e := image_eq_zero_of_notMem_tsupport j
  have d := fderiv_of_notMem_tsupport ℝ j
  rw [gate_drift]
  simp [gate,Jet.product,flow,scalar,e,d]

theorem atScale_mem (a : ContDiff ℝ ∞ h) (ℓ : ℝ) : ContDiff ℝ ∞ (atScale h ℓ) :=
  a.comp (contDiff_id.const_smul _)

theorem scale_local (η : Space → ℝ) (ℓ : ℝ) :
    Local (gate y i (atScale η ℓ) u) (tsupport η) ℓ := by
  intro s b
  apply gate_off
  have c : Continuous (fun x : Space => ℓ⁻¹ • x) := by fun_prop
  have q : tsupport (atScale η ℓ) ⊆ (fun x : Space => ℓ⁻¹ • x) ⁻¹' tsupport η :=
    closure_minimal (fun _ h => subset_closure h) ((isClosed_tsupport η).preimage c)
  exact fun j => b (q j)

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
