/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinProcess

/-! # Initial endpoints and invariants of the completed histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable {y₀ : Y}
variable {P : Measure (Trail Z Y)}
variable [IsMarkovKernel K]

def origin (h : Trail Z Y) := h.2.1

theorem origin_meas : Measurable (origin (Z:=Z) (Y:=Y)) := measurable_snd.fst

theorem Process.first (p : Process μ s e α β χ y₀ K P) : (done e K P).map origin = α := by
  let := p.finite
  have q := congrArg (Measure.map origin) p.balance
  have a : (draw K P).map (origin ∘ extend e) = P.map origin :=
    (Measure.map_map origin_meas measurable_fst).symm.trans
      (congrArg (Measure.map origin) draw_history)
  have b : α.map (origin ∘ seed y₀) = α := Measure.map_id
  rw [Measure.map_add _ _ origin_meas,Measure.map_add _ _ origin_meas,
    Measure.map_map origin_meas (seed_meas y₀),Measure.map_map origin_meas (extend_meas p.finish),
    a,b,add_comm α] at q
  exact (Measure.add_right_inj _ _ _).mp q

theorem Process.link (p : Process μ s e α β χ y₀ K P) [MeasurableEq Z] :
    ∀ᵐ q ∂draw K P, s q.2.1 = q.1.1 := by
  let := p.finite
  have b : ∀ᵐ q ∂(draw K P).map point, s q.2.1 = q.1 := by
    rw [draw_point,p.current]
    exact p.attached
  exact (ae_map_iff (p:=fun q : Z × Y × Bool => s q.2.1 = q.1)
    point_meas.aemeasurable (measurableSet_eq_fun
      (p.start.comp measurable_snd.fst) measurable_fst)).mp b

omit [IsMarkovKernel K] in
theorem Process.positive (p : Process μ s e α β χ y₀ K P) :
    ∀ᵐ h ∂done e K P, 0 < length h := by
  apply (ae_map_iff (extend_meas p.finish).aemeasurable
    (measurableSet_lt measurable_const length_meas)).mpr
  exact ae_of_all _ fun _ => Nat.zero_lt_succ _

theorem Process.invariant (p : Process μ s e α β χ y₀ K P)
    {A : Set (Trail Z Y)} (m : MeasurableSet A)
    (b : ∀ z, seed y₀ z ∈ A)
    (r : ∀ᵐ q ∂draw K P, q.1 ∈ A → extend e q ∈ A) :
    ∀ᵐ h ∂done e K P, h ∈ A := by
  let := p.finite
  have u : (draw K P) (extend e ⁻¹' Aᶜ) ≤ (draw K P) (Prod.fst ⁻¹' Aᶜ) := by
    apply measure_mono_ae
    filter_upwards [r] with q h
    exact mt h
  have j := congrArg (fun M : Measure (Trail Z Y) => M Aᶜ) p.balance
  have k : seed y₀ ⁻¹' Aᶜ = ∅ := by ext z; simp [b z]
  have f : (draw K P) (Prod.fst ⁻¹' Aᶜ) = P Aᶜ := by
    rw [← Measure.fst_apply m.compl,draw_history]
  change (P + done e K P) Aᶜ = _ at j
  simp only [add_apply,Measure.map_apply (seed_meas y₀) m.compl,
    Measure.map_apply (extend_meas p.finish) m.compl,k,measure_empty,zero_add] at j
  apply ae_iff.mpr
  apply le_antisymm _ zero_le
  exact ENNReal.le_of_add_le_add_left (measure_ne_top P Aᶜ)
    (by rw [add_zero]; exact j.trans_le (u.trans_eq f))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
