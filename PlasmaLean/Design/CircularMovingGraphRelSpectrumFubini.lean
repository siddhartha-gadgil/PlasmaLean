/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumReal

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open Average (Spacetime)

abbrev XP := Spacetime × Space

def Represents (T : ℝ) (i : Fin 6) (w : ℝ → Total) (F : XP → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, ∀ᵐ v : Space,
    F (WithLp.toLp 2 (t,x),v) = w t (x,i,v)

def timeSlice (i : Fin 6) (w : ℝ → Total) (b : XP → ℝ) (t : ℝ) :=
  slice i (w t) (fun z => b (WithLp.toLp 2 (t,z.1),z.2))

theorem Represents.fubini {T : ℝ} (p : 0 ≤ T) {i : Fin 6} {w : ℝ → Total} {F : XP → ℝ}
    (r : Represents T i w F) {b : XP → ℝ} (off : ∀ z : XP, z.1 ∉ slab T → b z = 0)
    (I : Integrable (fun z => F z * b z) volume) :
    IntervalIntegrable (timeSlice i w b) volume 0 T ∧
    (∫ t in (0:ℝ)..T, timeSlice i w b t) = ∫ z, F z * b z := by
  let J := fun y : Spacetime => ∫ v : Space, F (y,v) * b (y,v)
  let C := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph
  have mp : MeasurePreserving C volume volume := WithLp.volume_preserving_toLp ℝ Space
  rw [Measure.volume_eq_prod] at I
  have j : Integrable J volume := I.integral_prod_left
  have l := (mp.integrable_comp j.aestronglyMeasurable).mpr j
  rw [Measure.volume_eq_prod] at l
  let g := fun t : ℝ => ∫ x : Space, J (C (t,x))
  have e : timeSlice i w b =ᵐ[volume.restrict (Ioc 0 T)] g := by
    filter_upwards [r] with t h
    apply integral_congr_ae
    filter_upwards [h] with x h'
    apply integral_congr_ae
    filter_upwards [h'] with v h''
    exact congrArg (· * b (C (t,x),v)) h''.symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr
    (l.integral_prod_left.integrableOn.congr_fun_ae e.symm),?_⟩
  rw [intervalIntegral.integral_of_le p,integral_congr_ae e,
    Measure.volume_eq_prod Spacetime Space,integral_prod _ I]
  change _ = ∫ y, J y
  rw [← mp.integral_comp C.measurableEmbedding J,Measure.volume_eq_prod,integral_prod (fun x => J (C x)) l]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t h
  have k (x v : Space) : b (C (t,x),v) = 0 := off _ (fun u => h ⟨u.1,u.2.le⟩)
  simp [g,J,k]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
