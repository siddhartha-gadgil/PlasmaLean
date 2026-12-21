/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularStraightening

/-! # A commuting coboundary vanishes for the elliptic return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation Set

private def metricForm (x y : Plane) := x.1*y.1 + 11*x.2*y.2

private theorem invariant_metric (x y : Plane) :
    metricForm (monodromy x) (monodromy y) = metricForm x y := by
  have c : cos (3*(2*π)) = 1 := by
    rw [show (3:ℝ)*(2*π) = 2*π+2*π+2*π by ring]; simp
  have s : sin (3*(2*π)) = 0 := by
    rw [show (3:ℝ)*(2*π) = 2*π+2*π+2*π by ring]; simp
  have hw : omega ≠ 0 := by unfold omega; positivity
  have hw' : 4*omega^2 = 11 := by rw [omega_sq]; norm_num
  simp only [metricForm,monodromy,X,Y,c,s,one_mul,zero_mul,sub_zero,zero_add,
    Rotation.u,Rotation.v]
  field_simp
  ring_nf
  rw [show omega^2 = 11/4 by linarith]
  linear_combination (11*x.1*y.1 + 121*x.2*y.2) * sin_sq_add_cos_sq (omega*π*2)

private theorem metric_zero (x : Plane) (h : metricForm x x = 0) : x = 0 := by
  unfold metricForm at h
  ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
    nlinarith [sq_nonneg x.1,sq_nonneg x.2]

/-- Along the return the pairing of the translated transfer with the
commuting term increases by its squared length. On each compact invariant
level set this increment must vanish. -/
theorem semisimple (F G : Plane → Plane) (cf : Continuous F)
    (hf : ∀ z, F (monodromy z) - monodromy (F z) = G z)
    (hg : ∀ z, G (monodromy z) = monodromy (G z)) : G = 0 := by
  have cm : Continuous monodromy := by
    unfold monodromy X Y Rotation.u Rotation.v
    fun_prop
  have cg : Continuous G := (show Continuous
      (fun z => F (monodromy z) - monodromy (F z)) by fun_prop).congr hf
  let H := fun z => metricForm (F (monodromy z)) (G z)
  have ch : Continuous H := by unfold H metricForm; fun_prop
  funext z
  let S := {y : Plane | metricForm y y = metricForm z z ∧
    metricForm (G y) (G y) = metricForm (G z) (G z)}
  have cs : IsClosed S := by
    change IsClosed ({y : Plane | metricForm y y = metricForm z z} ∩
      {y : Plane | metricForm (G y) (G y) = metricForm (G z) (G z)})
    apply IsClosed.inter
    · exact isClosed_eq (by unfold metricForm; fun_prop) continuous_const
    · exact isClosed_eq (by unfold metricForm; fun_prop) continuous_const
  have compact : IsCompact S := by
    apply (isCompact_closedBall (0 : Plane) (1 + metricForm z z)).of_isClosed_subset cs
    intro y hy
    have eq := hy.1
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,
      Real.norm_eq_abs,Real.norm_eq_abs]
    unfold metricForm at eq ⊢
    constructor <;> apply abs_le.mpr <;> constructor <;>
      nlinarith [sq_nonneg y.1,sq_nonneg y.2,sq_nonneg (y.1-1),sq_nonneg (y.1+1),
        sq_nonneg (y.2-1),sq_nonneg (y.2+1)]
  obtain ⟨y,hy,hmax⟩ := compact.exists_isMaxOn ⟨z,rfl,rfl⟩ ch.continuousOn
  have hm : monodromy y ∈ S := by
    refine ⟨(invariant_metric y y).trans hy.1,?_⟩
    rw [hg,invariant_metric,hy.2]
  have step : H (monodromy y) = H y + metricForm (G y) (G y) := by
    unfold H
    rw [sub_eq_iff_eq_add.mp (hf (monodromy y)),hg y]
    have add (a b c : Plane) : metricForm (a+b) c = metricForm b c + metricForm a c := by
      simp only [metricForm,Prod.fst_add,Prod.snd_add]
      ring
    rw [add,invariant_metric,invariant_metric]
  have hle : H (monodromy y) ≤ H y := hmax hm
  rw [step,hy.2] at hle
  apply metric_zero
  have pos : 0 ≤ metricForm (G z) (G z) := by
    unfold metricForm
    nlinarith [sq_nonneg (G z).1,sq_nonneg (G z).2]
  linarith

end PlasmaLean.Circular.Construction.Flow
