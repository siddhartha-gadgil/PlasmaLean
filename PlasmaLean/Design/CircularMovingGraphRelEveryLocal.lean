/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEverySeparate

/-! # Extension of local agreement to all closed time slices -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open GraphMetric.Cuts Sample
namespace Every

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {L R M e t D : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell} {a : Space → ℝ}

variable (p : Traces b P masses (charges e) rate 10 L R M g x₀ U H J u)

include p in
theorem read_int (d : Sensor) (t : ℝ) : Integrable (fun x => d.read (u t x)) := by
  have h : StronglyMeasurable (fun x => d.read (u t x)) :=
    d.cont.comp_stronglyMeasurable (p.meas.comp_measurable (measurable_const.prodMk measurable_id))
  obtain ⟨C,_,b⟩ := d.bounded
  let Z := closedBall (0:Space) R
  have i : Integrable (Z.indicator (fun _ => Species.μ.real (allSlots L) * (M*C))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  refine i.mono' h.aestronglyMeasurable ?_
  filter_upwards with x
  by_cases z : x ∈ Z
  · rw [indicator_of_mem z]
    exact integralTest_bound (φ:=d.weight) (p.box t x) (p.support t x) (fun y _ => b y)
  rw [indicator_of_notMem z,p.spatial t x z,Sensor.read_eq]
  have j : (∫ y, d.h y • (0 : Cell) (d.i,y)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 Species.μ) d.i] with y l
    rw [l,Pi.zero_apply,smul_zero]; rfl
  rw [j,norm_zero]

include p in
theorem local_eq (w : WholePulse b P masses (charges e) rate 10 L R M g x₀ U H J)
    (pm : 0 ≤ M) (mh : Measurable H) (ih : IntegrableOn H (ball 0 (R+1)))
    (hr : ∀ i, Measurable (rate i)) (sg : Singular L rate)
    (z : Space) {V : ℝ → Cell} (cv : Continuous V)
    (ae : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ x ∂volume.restrict (ball z 1),
      u t x = V t) :
    ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ x ∂volume.restrict (ball z 1), u t x = V t := by
  intro t ht
  apply separate (g:=fun _ => V t)
  intro d
  have a := read_int p d t
  have l : LocallyIntegrable (fun x => d.read (u t x) - d.read (V t)) :=
    a.locallyIntegrable.sub (locallyIntegrable_const _)
  apply (ae_restrict_iff' measurableSet_ball).mpr
  suffices h : ∀ᵐ x, x ∈ ball z 1 → d.read (u t x) - d.read (V t) = 0 from
    h.mono fun _ r j => sub_eq_zero.mp (r j)
  apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (l.locallyIntegrableOn _)
  intro φ c k sub
  obtain ⟨ψ,j,y,h⟩ := d.test c k
  have tc : ContinuousOn (fun s => ∫ x, φ x * d.read (u s x)) (Icc 0 10) := by
    apply (rhs w (by norm_num) pm mh ih masses_pos hr sg j y).congr
    intro s hs
    simpa only [h s hs] using p.trace s hs ψ j y
  have a' : (fun s => ∫ x, φ x * d.read (u s x)) =ᵐ[volume.restrict (Icc 0 10)]
      fun s => (∫ x, φ x) * d.read (V s) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae] with s l
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp l] with x e
    by_cases r : x ∈ ball z 1
    · rw [e r]
    rw [image_eq_zero_of_notMem_tsupport (mt (@sub x) r),zero_mul,zero_mul]
  have e := Measure.eqOn_of_ae_eq a' tc
    (continuous_const.mul (d.cont.comp cv)).continuousOn
    (by rw [interior_Icc,closure_Ioo (by norm_num : (0:ℝ) ≠ 10)]) ht
  obtain ⟨C,b⟩ := k.exists_bound_of_continuous c.continuous
  simp only [smul_eq_mul,mul_sub]
  rw [integral_sub (a.bdd_mul c.continuous.aestronglyMeasurable (ae_of_all _ b))
    ((c.continuous.integrable_of_hasCompactSupport k).mul_const _),integral_mul_const]
  exact sub_eq_zero.mpr e

end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
