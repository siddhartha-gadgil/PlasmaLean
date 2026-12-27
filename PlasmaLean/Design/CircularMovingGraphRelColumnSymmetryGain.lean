/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSymmetryFlight

/-! # Translation of gain operators in a shrinking ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open RelJump

variable {q : Fin 6 → ℝ} {T ρ M N P δ : ℝ} {G : ℝ → Cell → Cell}
    (a : Source q T ρ M N P G) {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i))

theorem curry_move (y : Space) (u : Total) :
    ∀ᵐ x, atPoint (move y u) x = atPoint u (x+y) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top (move y u),
    (measurePreserving_add_right volume y).quasiMeasurePreserving.ae
      (RelFiber.curry_ae ENNReal.one_ne_top u),Measure.ae_ae_of_ae_prod (move_ae y u)]
    with x b c d
  apply Lp.ext
  filter_upwards [b,c,d] with z w i j
  exact w.trans (j.trans i.symm)

theorem at_spatial (t : ℝ) (u : Total) :
    ∀ᵐ x, atPoint (a.spatial t u) x = G t (atPoint u x) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top (a.spatial t u),
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t u] with x b c
  exact Lp.ext (b.trans c.symm)

theorem gain_move (δ : ℝ) (y : Space) (t : ℝ) (u : Total) :
    move y (a.gain h δ t u) = a.gain h δ t (move y u) := by
  have c : move y (a.spatial t u) = a.spatial t (move y u) := by
    apply (RelFiber.curry (p:=1) ENNReal.one_ne_top).injective
    apply Lp.ext
    filter_upwards [curry_move y (a.spatial t u),at_spatial a t (move y u),
      (measurePreserving_add_right volume y).quasiMeasurePreserving.ae (at_spatial a t u),
      curry_move y u] with x b d i j
    exact b.trans (i.trans ((congrArg (G t) j.symm).trans d.symm))
  unfold Source.gain rotateGain
  rw [map_add,c,map_smul]
  congr 2
  apply Lp.ext
  let l := multi h δ
  filter_upwards [move_ae y (l.mix 1 u),(mp y).quasiMeasurePreserving.ae (l.mix_ae 1 u),
    l.mix_ae 1 (move y u),ae_all_iff.mpr (fun k =>
      (l.mp k).quasiMeasurePreserving.ae (move_ae y u))] with z i j b d
  change move y (l.mix 1 u) z = l.mix 1 (move y u) z
  rw [i,Function.comp_apply,j,b]
  simp_rw [d]
  rfl

def bound (δ : ℝ) := a.K + ‖δ⁻¹ • (multi h δ).mix 1‖₊

theorem gain (δ : ℝ) : Gain (a.gain h δ) (bound a h δ) T := by
  have j := RelFiber.lift_gain ENNReal.one_ne_top a.joint a.lip a.zero T
  exact ⟨j.joint.add ((δ⁻¹ • (multi h δ).mix 1).continuous.comp continuous_snd),
      fun t ht => (j.lip t ht).add (δ⁻¹ • (multi h δ).mix 1).lipschitzWith⟩

theorem gain_inside (δ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) (R : ℝ) (u v : Total) :
    ‖inside 0 R (a.gain h δ t u - a.gain h δ t v)‖ ≤
      bound a h δ * ‖inside 0 R (u-v)‖ := by
  let w := u - inside 0 R (u-v)
  have eq : ∀ᵐ z ∂ν, z.1 ∈ closedBall 0 R → w z = v z := by
    filter_upwards [inside_ae 0 R (u-v),Lp.coeFn_sub u (inside 0 R (u-v)),Lp.coeFn_sub u v]
      with z i j k m
    unfold w
    rw [j,Pi.sub_apply,i,indicator_of_mem (show z ∈ (outside 0 R)ᶜ from
      not_lt.mpr (mem_closedBall.mp m)),k,Pi.sub_apply,sub_sub_cancel]
  have sp : inside 0 R (a.spatial t w - a.spatial t v) = 0 := by
    apply (RelFiber.curry (p:=1) ENNReal.one_ne_top).injective
    rw [map_zero]
    apply Lp.ext
    let y := a.spatial t w - a.spatial t v
    filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top (inside 0 R y),
      Measure.ae_ae_of_ae_prod (inside_ae 0 R y),Measure.ae_ae_of_ae_prod eq,
      RelFiber.curry_ae ENNReal.one_ne_top w,RelFiber.curry_ae ENNReal.one_ne_top v,
      RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t w,
      RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t v,
      Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (a.spatial t w) (a.spatial t v)),
      Lp.coeFn_zero Cell 1 (volume : Measure Space)] with x i j e b c l r d z
    rw [z,Pi.zero_apply]
    apply Lp.ext
    filter_upwards [i,j,l,r,d,Lp.coeFn_zero ℝ 1 Species.μ] with p m n g f k o
    change (inside 0 R y |> RelFiber.curry ENNReal.one_ne_top) x p = _
    rw [m,n,o,Pi.zero_apply]
    by_cases q : x ∈ closedBall (0:Space) R
    · have d : atPoint w x = atPoint v x := by
        apply Lp.ext
        filter_upwards [b,c,e] with p a b h
        exact a.trans ((h q).trans b.symm)
      rw [indicator_of_mem (show (x,p) ∈ (outside 0 R)ᶜ from not_lt.mpr (mem_closedBall.mp q))]
      change G t (atPoint w x) p = a.spatial t w (x,p) at g
      change G t (atPoint v x) p = a.spatial t v (x,p) at f
      unfold y
      rw [k,Pi.sub_apply,← g,← f,d,sub_self]
    rw [indicator_of_notMem (show (x,p) ∉ (outside 0 R)ᶜ from
      not_not.mpr (lt_of_not_ge (show ¬dist x 0 ≤ R from q)))]
  have mix : inside 0 R ((multi h δ).mix 1 (w-v)) = 0 := by
    apply (inside_zero ..).mpr
    have e : ∀ᵐ z ∂ν, z.1 ∉ (closedBall 0 R)ᶜ → (w-v) z = 0 := by
      filter_upwards [eq,Lp.coeFn_sub w v] with z b i j
      rw [i,Pi.sub_apply,b (not_not.mp j),sub_self]
    exact ((multi h δ).mix_preserves 1 (S := {z | z.1 ∈ (closedBall 0 R)ᶜ}) e
      (fun _ _ k => k)).mono fun _ g a => g (not_not.mpr a)
  have b := (gain a h δ).lip t ht |>.norm_sub_le u w
  rw [show u-w = inside 0 R (u-v) from sub_sub_cancel ..] at b
  refine le_trans ?_ b
  have i : inside 0 R (a.gain h δ t w - a.gain h δ t v) = 0 := by
    unfold Source.gain rotateGain
    rw [add_sub_add_comm,← smul_sub,← map_sub,map_add,sp,map_smul,mix,smul_zero,zero_add]
  rw [map_sub,sub_eq_zero] at i
  have j := inside_le 0 R (a.gain h δ t u - a.gain h δ t w)
  rwa [map_sub,i,← map_sub] at j

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
