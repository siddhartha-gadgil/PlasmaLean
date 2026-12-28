/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxGlancing

/-! # Sharp box averages compared to the signed streaming term -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


open PlanarResponse.Opening

variable (pr : 0 < R) {f : Total} {M : ℝ} {c : Space}

def absolute (e L : ℝ) (K : Set Space) (c : Space) (f : Total) :=
  ∫ x in K, |kineticCurrent e L f (x+c) 1|

def stock (L : ℝ) (K : Set Space) (c : Space) (f : Total) :=
  ∫ x in K, kineticCarriers L f (x+c)

def main (pr : 0 < R) (z b h e a : ℝ) (c : Space) (f : Total) (x : Space) :=
  lateral pr z b h x * reading (velocityWeight e a) f (x+c)

theorem lateral_cont (pr : 0 < R) (z b h : ℝ) : Continuous (lateral pr z b h) := by
  have k (d : ℝ) : Continuous (kernel z d) := by
    unfold kernel
    exact (slit.continuous.comp (by fun_prop : Continuous (fun x : Space => (x 1-z)/d))).mul
      continuous_const
  exact (cap pr).continuous.mul ((k b).sub (k (h/2)))

theorem main_int (z b h e a : ℝ) (c : Space) (f : Total) :
    Integrable (main pr z b h e a c f) := by
  have k : HasCompactSupport (lateral pr z b h) :=
    (cap pr).hasCompactSupport.mul_right (f':=fun x => kernel z b x - kernel z (h/2) x)
  have d := lateral_cont pr z b h
  obtain ⟨C,g⟩ := k.exists_bound_of_continuous d
  exact (((velocity_bounded e a).reading_int f).comp_add_right c).bdd_mul d.aestronglyMeasurable
    (ae_of_all _ g)

private theorem compare_at (pb : 0 < b) (ph : 0 < h) (x : Space) {J W V Y : ℝ}
    (j : |J| ≤ V + Y) (v : V ∈ Icc 0 W) :
    (patch R z b).indicator (fun _ => b⁻¹ * |J|) x ≤
      lateral pr z b h x * V +
      (patch (R+1) z h).indicator (fun _ => 2/h * W) x +
      (patch R z b).indicator (fun _ => b⁻¹ * Y) x := by
  have k : cap pr x * kernel z (h/2) x * V ≤
      (patch (R+1) z h).indicator (fun _ => 2/h * W) x := by
    have l := mul_le_mul_of_nonneg_right (upper (z:=z) pr ph x) v.1
    refine l.trans ?_
    by_cases q : x ∈ patch (R+1) z h
    · rw [indicator_of_mem q,indicator_of_mem q]
      exact mul_le_mul_of_nonneg_left v.2 (by positivity)
    rw [indicator_of_notMem q,indicator_of_notMem q,zero_mul]
  rw [lateral,mul_sub,sub_mul]
  by_cases q : x ∈ patch R z b
  · rw [indicator_of_mem q,indicator_of_mem q,lower pr pb q]
    linarith [mul_le_mul_of_nonneg_left j (inv_pos.mpr pb).le]
  rw [indicator_of_notMem q,indicator_of_notMem q,add_zero]
  linarith [mul_nonneg (mul_nonneg ((cap pr).nonneg (x:=x)) (kernel_pos (z:=z) pb x)) v.1]

theorem compare_boxes (pb : 0 < b) (ph : 0 < h) (pa : 0 < a)
    (e : ℝ) (pm : 0 ≤ M) (u : Box M f) (off : Supported L f) (z : ℝ) (c : Space) :
    b⁻¹ * absolute e L (patch R z b) c f ≤ (∫ x, main pr z b h e a c f x) +
      2/h * (|e| * stock L (patch (R+1) z h) c f) + area R * glance e L M * a := by
  obtain ⟨i,j⟩ := kinetic_int off e c
  have i₁ := ((i.const_mul b⁻¹).indicator (patch_meas R z b))
  have i₂ := (((j.const_mul |e|).const_mul (2/h)).indicator (patch_meas (R+1) z h))
  let A := b⁻¹ * (glance e L M * a)
  have i₃ : Integrable ((patch R z b).indicator (fun _ => A)) :=
    (integrable_indicator_iff (patch_meas ..)).mpr (integrableOn_const (patch_compact ..).measure_ne_top)
  have g := main_int pr z b h e a c f
  have m : (∫ x, (patch R z b).indicator (fun x => b⁻¹ * |kineticCurrent e L f (x+c) 1|) x)
      ≤ ∫ x, main pr z b h e a c f x +
        (patch (R+1) z h).indicator (fun x => 2/h * (|e| * kineticCarriers L f (x+c))) x +
        (patch R z b).indicator (fun _ => A) x := by
    apply integral_mono_ae i₁ ((g.add i₂).add i₃)
    filter_upwards [(measurePreserving_add_right volume c).quasiMeasurePreserving.ae
      (comparison pa e u off)] with x l
    have v := compare_at pr pb ph x (z:=z) l.2 l.1
    simp only [main,A,Pi.add_apply,indicator] at v ⊢
    exact v
  rw [integral_add (f:=fun x => main pr z b h e a c f x +
    (patch (R+1) z h).indicator (fun x => 2/h * (|e| * kineticCarriers L f (x+c))) x) (g.add i₂) i₃,integral_add g i₂,integral_indicator (patch_meas ..),
    integral_indicator (patch_meas ..),integral_indicator (patch_meas ..),integral_const_mul,
    integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul] at m
  refine m.trans (add_le_add le_rfl ?_)
  have l := glance_pos e L pm
  exact (mul_le_mul_of_nonneg_right (width_bound R z pb.le) (show 0 ≤ A by unfold A; positivity)).trans_eq
    (by unfold A; field_simp)

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
