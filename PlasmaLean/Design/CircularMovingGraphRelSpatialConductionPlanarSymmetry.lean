/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarBeam

/-! # Spherical momentum reduction of the streaming response -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

variable {m t σ : ℝ}


variable {μ : Measure Space}

/-- Relativistic inverse-energy moment and one diagonal second moment.
Both use the same mass and law as the streaming calculation. -/
def massMoment (m : ℝ) (μ : Measure Space) := ∫ p, (H m p)⁻¹ ∂μ
def diagonal (m : ℝ) (μ : Measure Space) (i : Fin 3) :=
  ∫ p, (V m p i)^2 * (H m p)⁻¹ ∂μ

theorem inv_integrable [IsFiniteMeasure μ] (hm : 0 < m) :
    Integrable (fun p => (H m p)⁻¹) μ := by
  have c : Continuous (fun p => H m p) := by unfold H; fun_prop
  apply Integrable.of_bound ((c.inv₀ (fun p => (H_pos hm p).ne')).aestronglyMeasurable) m⁻¹
  filter_upwards with p
  rw [Pi.inv_apply,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (H_pos hm p))]
  simpa [one_div] using one_div_le_one_div_of_le hm (energy_mass m p)

theorem massMoment_pos [IsFiniteMeasure μ] (hm : 0 < m) (hμ : 0 < μ univ) :
    0 < massMoment m μ := by
  apply (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun p => (inv_pos.mpr (H_pos hm p)).le)) (inv_integrable hm)).mpr
  have h : Function.support (fun p => (H m p)⁻¹) = univ :=
    eq_univ_of_forall (fun p => (inv_pos.mpr (H_pos hm p)).ne')
  rw [h]
  exact hμ

private theorem velocity_mul {g : Space → ℝ} (ig : Integrable g μ)
    (hm : 0 < m) (i : Fin 3) : Integrable (fun p => V m p i * g p) μ := by
  have c : Continuous (fun p => V m p i) := by have := (V_smooth hm).continuous; fun_prop
  exact ig.bdd_mul c.aestronglyMeasurable (ae_of_all _ (fun p =>
    (PiLp.norm_apply_le _ _).trans (V_bound hm p)))

theorem diagonal_integrable [IsFiniteMeasure μ] (hm : 0 < m) (i : Fin 3) :
    Integrable (fun p => (V m p i)^2 * (H m p)⁻¹) μ := by
  simp only [sq,mul_assoc]
  exact velocity_mul (velocity_mul (inv_integrable hm) hm i) hm i

theorem kernel_integrable [IsFiniteMeasure μ] (hm : 0 < m) (σ : ℝ)
    {E B : Space} (he : E 2 = 0) (hb : B 2 = 0) :
    Integrable (kernel m σ E B) μ := by
  have f := inv_integrable (μ:=μ) hm
  have g := (((f.sub (diagonal_integrable hm 1)).const_mul (E 1)).sub
    ((velocity_mul (velocity_mul f hm 1) hm 0).const_mul (E 0))).add
    ((velocity_mul f hm 2).const_mul (B 0))
  refine (g.add ((velocity_mul g hm 2).const_mul σ)).congr ?_
  filter_upwards with p
  simp only [Pi.add_apply,Pi.sub_apply,kernel,response_eq hm _ _ _ he hb]
  ring

def reflect (i : Fin 3) (f : Space → ℝ) (p : Space) :=
  (f p + f (Perturb.flip i p))/2

theorem reflect_integral (s : Rel.Kernel.Spherical μ) (i : Fin 3)
    {f : Space → ℝ} (hf : Integrable f μ) :
    Integrable (reflect i f) μ ∧ (∫ p, reflect i f p ∂μ) = ∫ p, f p ∂μ := by
  let e := Perturb.flip i
  have h := (s e).integral_comp e.toHomeomorph.measurableEmbedding f
  have j : Integrable (fun p => f (e p)) μ :=
    ((s e).integrable_comp hf.aestronglyMeasurable).mpr hf
  refine ⟨(hf.add j).div_const _,?_⟩
  unfold reflect
  rw [integral_div,integral_add hf j,h]
  ring

theorem V_flip (m : ℝ) (p : Space) (i j : Fin 3) :
    V m (Perturb.flip i p) j = if j = i then -V m p j else V m p j := by
  simp only [V,H,LinearIsometryEquiv.norm_map,PiLp.smul_apply,smul_eq_mul,Perturb.flip_apply]
  split <;> simp

theorem kernel_even (hm : 0 < m) (p : Space)
    {E B : Space} (he : E 2 = 0) (hb : B 2 = 0) :
    reflect 2 (reflect 0 (kernel m σ E B)) p =
      E 1 * ((H m p)⁻¹ - (V m p 1)^2 * (H m p)⁻¹) +
        (σ*B 0) * ((V m p 2)^2 * (H m p)⁻¹) := by
  simp only [reflect,kernel,response_eq hm _ _ _ he hb,V_flip,H,LinearIsometryEquiv.norm_map]
  norm_num
  ring

theorem diagonal_eq (s : Rel.Kernel.Spherical μ) (m : ℝ) (i j : Fin 3) :
    diagonal m μ i = diagonal m μ j := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have h := (s e).integral_comp e.toHomeomorph.measurableEmbedding
    (fun p => (V m p i)^2 * (H m p)⁻¹)
  have c (p : Space) : V m (e p) i = V m p j := by
    have e₀ : e p i = p j := by
      change p ((Equiv.swap i j).symm i) = p j
      simp
    simp only [V,H,LinearIsometryEquiv.norm_map,PiLp.smul_apply,e₀]
  unfold diagonal
  simp only [c,H,LinearIsometryEquiv.norm_map] at h
  exact h.symm

/-- The mixed velocity response disappears by reflection. The second
moment parallel to the current agrees with the normal moment. -/
theorem kernel_average [IsFiniteMeasure μ] (hm : 0 < m) (s : Rel.Kernel.Spherical μ)
    {E B : Space} (he : E 2 = 0) (hb : B 2 = 0) :
    (∫ p, kernel m σ E B p ∂μ) =
      E 1 * (massMoment m μ - diagonal m μ 1) + (σ*B 0) * diagonal m μ 1 := by
  obtain ⟨h,e⟩ := reflect_integral s 0 (kernel_integrable hm σ he hb)
  obtain ⟨_,f⟩ := reflect_integral s 2 h
  rw [← e,← f]
  simp_rw [kernel_even hm _ he hb]
  have i : Integrable (fun p => (H m p)⁻¹ - (V m p 1)^2 * (H m p)⁻¹) μ :=
    (inv_integrable hm).sub (diagonal_integrable hm 1)
  rw [integral_add (i.const_mul _) ((diagonal_integrable hm 2).const_mul _),
    integral_const_mul,integral_const_mul,integral_sub (inv_integrable hm)
      (diagonal_integrable hm 1)]
  change E 1 * (massMoment m μ - diagonal m μ 1) + (σ*B 0) * diagonal m μ 2 = _
  rw [diagonal_eq s m 2 1]

/-- The second moment is bounded by a third of the total, by the
speed limit. Thus the difference of the electric and magnetic
coefficients retains at least a third of the inverse-energy moment. -/
theorem diagonal_three [IsFiniteMeasure μ] (hm : 0 < m) (s : Rel.Kernel.Spherical μ) :
    3 * diagonal m μ 1 ≤ massMoment m μ := by
  let f := fun (i : Fin 3) (p : Space) => (V m p i)^2 * (H m p)⁻¹
  have i (j : Fin 3) : Integrable (f j) μ := diagonal_integrable hm _
  have a : Integrable (fun p => f 0 p + f 1 p) μ := (i 0).add (i 1)
  have b : Integrable (fun p => f 0 p + f 1 p + f 2 p) μ := a.add (i 2)
  have h : ∀ p, f 0 p + f 1 p + f 2 p ≤ (H m p)⁻¹ := by
    intro p
    simp only [f,← add_mul]
    apply mul_le_of_le_one_left (inv_nonneg.mpr (H_pos hm p).le)
    have c : ‖V m p‖^2 ≤ 1 := by nlinarith [V_bound hm p,norm_nonneg (V m p)]
    simpa only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs] using c
  have k := integral_mono b (inv_integrable hm) h
  rw [integral_add a (i 2),integral_add (i 0) (i 1)] at k
  change diagonal m μ 0 + diagonal m μ 1 + diagonal m μ 2 ≤ massMoment m μ at k
  rw [diagonal_eq s m 0 1,diagonal_eq s m 2 1] at k
  linarith

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
