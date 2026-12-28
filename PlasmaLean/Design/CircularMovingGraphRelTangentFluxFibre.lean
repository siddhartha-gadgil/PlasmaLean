/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxBoxes

/-! # Fiberwise remainder estimates for the weak kinetic action -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


variable {angle : Fin 6 → ℝ → ℝ} {δ M C K : ℝ}
    {c : Space} {f : Total} {D H : Flight.Field} {φ : Weight}

/-- Integrate a scalar phase density over momentum at a spatial point. -/
def fiber (g : Phase → ℝ) (x : Space) := ∫ y, g (x,y) ∂Species.μ

def acted (e : ℝ) (angle : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (D H : Flight.Field) (φ : Weight) (t : ℝ) (f : Total) (y : Phase) :=
  f y * totalAction e angle δ D H φ t y

theorem acted_int (reg : Test φ) (sm : ∀ i, ContDiff ℝ 1 (φ i))
    (m : ∀ i, Measurable (angle i)) (δ e : ℝ) (D H : Flight.Field) (t : ℝ) (f : Total) :
    Integrable (acted e angle δ D H φ t f) Species.ν ∧
    (∫ y, acted e angle δ D H φ t f y ∂Species.ν) =
      Pulse.moment φ t ((multi m δ).generator 1 δ f) +
      Pulse.moment (stream masses (charges e) D H φ) t f := by
  have j := Pulse.Discrepancy.Comparison.jump_int reg m δ t f
  have g := (stream_test masses (charges e) D H sm reg.supp masses_pos).weighted t f
  have u : acted e angle δ D H φ t f =
      (fun q => f q * eval (jumpWeight angle δ φ) t q) +
      (fun q => f q * eval (stream masses (charges e) D H φ) t q) := by
    funext q
    rw [acted,totalAction,mul_add,Pi.add_apply]
  rw [u,integral_add' j g,reg.jump_moment]
  exact ⟨j.add g,rfl⟩

theorem split_phase {g : Phase → ℝ} (i : Integrable g Species.ν) (c : Space) :
    Integrable (fun x => fiber g (x+c)) ∧
      (∫ x, fiber g (x+c)) = ∫ y, g y ∂Species.ν := by
  refine ⟨i.integral_prod_left.comp_add_right c,?_⟩
  rw [integral_add_right_eq_self (fiber g),integral_prod _ i]
  rfl

def localError (C K e : ℝ) (D H : Flight.Field) (t : ℝ) (x : Space) :=
  baseError C K e + fieldError C e * size D H t x

theorem localError_pos (pc : 0 ≤ C) (pk : 0 ≤ K) (e : ℝ)
    (D H : Flight.Field) (t : ℝ) (x : Space) : 0 ≤ localError C K e D H t x :=
  add_nonneg (baseError_pos pc pk _) (mul_nonneg (fieldError_pos pc _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem error_at (pr : 0 < R) (pb : 0 < b) (bh : b ≤ h)
    (m : ∀ i, Measurable (angle i)) (pδ : 0 < δ) (g : GateBound e a L angle C)
    (d : ∀ x, ‖fderiv ℝ (cap pr) x‖ ≤ K) (ht : t ∈ Icc (0:ℝ) 10)
    (u : Box M f) (off : Supported L f) (D H : Flight.Field) (c : Space) (z : ℝ) :
    let φ := Sample.offsetTest c (probe pr z b h L e a)
    ∀ᵐ x, ‖fiber (acted e angle δ D H φ t f) (x+c) - main pr z b h e a c f x‖ ≤
      (patch (R+1) z (2*h)).indicator
        (fun x => cellCap L M * localError C K e D H t (x+c)) x := by
  intro φ
  have reg : Test φ := Sample.offset_test _ (probe_regular pr).1
  have sm : ∀ i, ContDiff ℝ 1 (φ i) := Sample.offset_smooth _ (probe_regular pr).2
  have i := (acted_int reg sm m δ e D H t f).1
  have s := (measurePreserving_add_right volume c).quasiMeasurePreserving
  filter_upwards [s.ae (Measure.ae_ae_of_ae_prod (Column.test_box u)),
    s.ae (Measure.ae_ae_of_ae_prod off),s.ae i.prod_right_ae,
    s.ae ((velocity_bounded e a).phase_int f).prod_right_ae] with x y o j k
  rw [fiber,main,reading,← integral_const_mul,← integral_sub j (k.const_mul _)]
  by_cases q : x ∈ patch (R+1) z (2*h)
  · rw [indicator_of_mem q,cellCap,mul_assoc]
    refine fiber_limit (L:=L) ?_ ?_
    · filter_upwards [y,o] with p v w
      simp only [acted]
      rw [mul_left_comm (lateral pr z b h x),←mul_sub]
      have l := localError_pos g.pos ((norm_nonneg _).trans (d 0)) e D H t (x+c)
      by_cases b₁ : p.2 ∈ closedBall 0 L
      · rw [norm_mul]
        exact mul_le_mul v (action_bound pr g pδ d ht p b₁) (norm_nonneg _)
          ((norm_nonneg _).trans v)
      rw [w b₁,zero_mul,norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans v) l
    filter_upwards [o] with p w l
    simp only [acted,w l,zero_mul,mul_zero,sub_zero]
  rw [indicator_of_notMem q]
  have r : (fun y => acted e angle δ D H φ t f (x+c,y) -
      lateral pr z b h x * (f (x+c,y) * velocityWeight e a y)) =ᵐ[Species.μ] fun _ => 0 := by
    filter_upwards [o] with p w
    by_cases l : p.2 ∈ closedBall 0 L
    · simp only [acted,φ,action_off pr pb bh q ht p l,lateral_off pr pb bh q,
        mul_zero,zero_mul,sub_zero]
    simp only [acted,w l,zero_mul,mul_zero,sub_zero]
  rw [integral_congr_ae r,integral_zero,norm_zero]

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
