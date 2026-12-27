/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnReactionGate
/-! # Joint Lipschitz calculus for the direct physical sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal


namespace Direct
open Change.Variation

variable {η ε C L : ℝ} {v : Fin 6 → ℝ → ℝ} {F : Fin 6 → Y → ℝ}
    {U : ℝ → Cell}

variable {R B : ℝ} {G : Y → ℝ} {i : Fin 6}

def mkBound (R : ℝ) := surface * outer R + volume.real (ball (0:Space) (outer R))

theorem mkBound_nonneg (R : ℝ) : 0 ≤ mkBound R :=
  add_nonneg (mul_nonneg surface_nonneg (outer_pos _).le) measureReal_nonneg

theorem cap_mass {v : ℝ → ℝ} (h : Variation.Weight ε v) (p : 0 < ε) (R : ℝ) :
    Integrable (Variation.cap R v) ∧ (∫ x, Variation.cap R v x) ≤ mkBound R := by
  have c : IntegrableOn (fun y : Space => v ‖y‖) (closedBall 0 (outer R)) :=
    ((h.cont p).comp continuous_norm).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Space) (outer R))
  refine ⟨(c.mono_set ball_subset_closedBall).integrable_indicator measurableSet_ball,?_⟩
  unfold Variation.cap
  rw [integral_indicator measurableSet_ball]
  rcases h with rfl|rfl
  · exact (weight_mass p (outer_pos _).le).trans (le_add_of_nonneg_right measureReal_nonneg)
  rw [setIntegral_const,smul_eq_mul,mul_one]
  exact le_add_of_nonneg_left (mul_nonneg surface_nonneg (outer_pos _).le)

def coefficient (L R : ℝ) :=
  (1+L^2)*Variation.slope*mkBound R + Variation.mass R + Variation.slope

theorem coefficient_nonneg (L R : ℝ) : 0 ≤ coefficient L R := by
  have := mkBound_nonneg R
  have := mass_nonneg R
  have := slope_pos
  unfold coefficient
  positivity

variable (h : ∀ i, Variation.Weight ε (v i))
    (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1)
    (f : Data L C U F)

include f h p q l in
theorem budget (i : Fin 6) (R : ℝ) {s : Y} (d : ‖s‖ ≤ η) :
    let D := fun y : Y => Variation.major R (v i) y * (‖U (y.1+s.1)-U y.1‖ + η) +
      Variation.base (v i) y * |F i (y+s)-F i y|
    Integrable D ∧
    (∫ y, D y) ≤ coefficient L R * η * (1+totalA η v F) := by
  have ep := p.trans_le q
  obtain ⟨a,b⟩ := f.normal h p q l s.1 ((norm_fst_le s).trans d)
  obtain ⟨c,m⟩ := cap_mass (h i) ep R
  have j := ((h i).major_int ep R).mul_const η
  have k := ((f.slot i).shift_int (h i) ep (d.trans (q.trans l))).1
  let A := fun z => beta z * ‖U (z+s.1)-U z‖
  let H := fun y : Y => A y.1 * Variation.cap R (v i) y.2
  have g : Integrable H := a.mul_prod c
  dsimp only
  simp_rw [mul_add]
  have eq (y : Y) : Variation.major R (v i) y * ‖U (y.1+s.1)-U y.1‖ = H y := by
    unfold H A Variation.major
    ring
  simp_rw [eq]
  refine ⟨(g.add j).add k,?_⟩
  have w : Integrable (fun y => H y + Variation.major R (v i) y * η) := g.add j
  rw [integral_add w k,integral_add g j,integral_mul_const]
  have u : (∫ y, H y) ≤ ((1+L^2)*Variation.slope*η*totalA η v F)*mkBound R := by
    unfold H
    rw [Measure.volume_eq_prod,integral_prod_mul]
    exact mul_le_mul b m (integral_nonneg fun _ =>
      indicator_nonneg (fun _ _ => (h i).nonneg _) _) ((integral_nonneg fun _ =>
          mul_nonneg (beta_pos _).le (norm_nonneg _)).trans b)
  have n := fun j => A_nonneg (h j) p (F j)
  have o := Finset.single_le_sum (f:=fun j => Variation.A η (v j) (F j))
    (fun j _ => n j) (Finset.mem_univ i)
  refine (add_le_add (add_le_add u (mul_le_mul_of_nonneg_right
    ((h i).major_mass ep R) p.le)) ((f.slot i).directional (h i) p q l d)).trans ?_
  have r : 0 ≤ totalA η v F := (n i).trans o
  have := mkBound_nonneg R
  have := mass_nonneg R
  have := slope_pos
  unfold coefficient
  change Variation.A η (v i) (F i) ≤ totalA η v F at o
  have left : 0 ≤ (1+L^2)*Variation.slope*mkBound R*η + Variation.mass R*η*totalA η v F +
      Variation.slope*η := by positivity
  linear_combination Variation.slope*η*o + left

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

include f h p q l in
theorem directional (g : Slot R B G) {K : ℝ} (k : 0 ≤ K)
    {s : Y} (d : ‖s‖ ≤ η)
    (lip : ∀ᵐ y : Y, |G (y+s)-G y| ≤ K *
      (‖U (y.1+s.1)-U y.1‖ + ‖s.2‖ + |F i (y+s)-F i y|)) :
    modulus (Variation.base (v i)) G s ≤ K * (coefficient L R * η * (1+totalA η v F)) := by
  obtain ⟨m,u⟩ := budget h p q l f i R d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u k)
  rw [← integral_const_mul]
  apply integral_mono_ae (g.shift_int (h i) (p.trans_le q) (d.trans (q.trans l))).1
    (m.const_mul K)
  filter_upwards [lip] with y a
  by_cases b : y.2 ∈ ball (0:Space) (outer R)
  · have t : Variation.major R (v i) y = Variation.base (v i) y := by
      unfold Variation.major Variation.cap Variation.base
      rw [indicator_of_mem b]
    rw [t,← mul_add,mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl ((norm_snd_le s).trans d)) le_rfl) k))
      ((h i).base_nonneg y)
  have m := (h i).major_nonneg R y
  have n := (h i).base_nonneg y
  rw [mem_ball_zero_iff,not_lt,outer] at b
  have t := (norm_snd_le s).trans (d.trans (q.trans l))
  have z : R < ‖(y+s).2‖ := by
    rw [Prod.snd_add]
    have v := norm_sub_le (y.2+s.2) s.2
    rw [add_sub_cancel_right] at v
    linarith [le_abs_self R]
  rw [g.off _ z,g.off _ (by linarith [le_abs_self R] : R < ‖y.2‖),
    sub_self,abs_zero,mul_zero]
  positivity

theorem source_bound (d : Calibrated) (P : Parameters) (C L R : ℝ) (pc : 0 ≤ C) (i : Fin 6) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η ε B : ℝ} {v : Fin 6 → ℝ → ℝ} {F : Fin 6 → Y → ℝ}
      {U : ℝ → Cell} {G : Y → ℝ}, (∀ j, Variation.Weight ε (v j)) →
      0 < η → η ≤ ε → ε ≤ 1 → Data L C U F → (∀ᵐ z, Kinetic.Packed P C L (U z)) →
      Slot R B G → (∀ᵐ z, ∀ᵐ x, G (z,x) = direct d P i (U z) x) →
      Variation.A η (v i) G ≤ K * (1 + totalA η v F) := by
  obtain ⟨E,⟨K,k,_,lip⟩,eq⟩ := represent d P i C L pc
  refine ⟨K*coefficient L R,mul_nonneg k (coefficient_nonneg _ _),?_⟩
  intro η ε B v F U G h p q l f u g m
  have r : ∀ᵐ z, ∀ᵐ x, G (z,x) = E (U z) x (F i (z,x)) := by
    filter_upwards [f.rep,u,m] with z j a b
    filter_upwards [b,j i,eq _ a] with x j e t
    exact j.trans (t.trans (by rw [e]))
  apply le_trans (g.kernel_estimate (h i) p q l (kernel_rectangle p)
    (B:=K*(coefficient L R * η * (1+totalA η v F))) ?_)
  · rw [rectangle_integral p p]
    exact le_of_eq (by field_simp)
  intro s d
  apply directional h p q l f g k d
  have t := (f.normal h p q l s.1 ((norm_fst_le s).trans d)).1.aemeasurable
  let D := fun z => ‖U (z+s.1)-U z‖
  have md : AEMeasurable D volume := by
    have w := t.div beta_smooth.continuous.measurable.aemeasurable
    exact w.congr (ae_of_all _ fun z => mul_div_cancel_left₀ _ (beta_pos z).ne')
  let J := md.mk D
  have j : Measurable J := md.measurable_mk
  rw [Measure.volume_eq_prod]
  have eqD : ∀ᵐ y : Y ∂(volume.prod volume), D y.1 = J y.1 :=
    Measure.quasiMeasurePreserving_fst.ae md.ae_eq_mk
  have b : ∀ᵐ y : Y ∂(volume.prod volume), |G (y+s)-G y| ≤ K *
      (J y.1 + ‖s.2‖ + |F i (y+s)-F i y|) := by
    have mg := g.meas
    have mf := (f.slot i).meas
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) (by fun_prop))).mpr
    filter_upwards [r,(measurePreserving_add_right volume s.1).quasiMeasurePreserving.ae r,
      md.ae_eq_mk] with z a b e
    filter_upwards [a,(measurePreserving_add_right volume s.2).quasiMeasurePreserving.ae b]
      with x y w
    have n (y : Y) : |F i y| ≤ C := by simpa [Real.norm_eq_abs] using (f.slot i).bound y
    change |G (z+s.1,x+s.2)-G (z,x)| ≤ K *
      (J z + ‖s.2‖ + |F i (z+s.1,x+s.2)-F i (z,x)|)
    rw [y,w,show J z = _ from e.symm]
    simpa only [add_sub_cancel_left,D] using
      lip (U (z+s.1)) (U z) (x+s.2) x _ _ (n (z+s.1,x+s.2)) (n (z,x))
  filter_upwards [b,eqD] with y a e
  rw [← e] at a
  exact a

end Direct
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
