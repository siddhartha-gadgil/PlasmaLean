/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnBirth
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainTotal
/-! # Weighted cell comparison at fixed momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal


namespace Comparison
open Change.Variation

variable {C L ε : ℝ} {P : Parameters} {d : Calibrated} {u v : Cell}
    {weight : ℝ → ℝ} {V : Fin 6 → ℝ → ℝ}

def slot (u : Cell) (i : Fin 6) (x : Space) := u (i,x)

def output (d : Calibrated) (P : Parameters) (u : Cell) (i : Fin 6) (x : Space) :=
  rawLaw d P u (i,x)

def distW (weight : ℝ → ℝ) (f g : Space → ℝ) :=
  ∫ x, weight ‖x‖ * |f x-g x|

def gap (V : Fin 6 → ℝ → ℝ) (f g : Fin 6 → Space → ℝ) :=
  ∑ i, distW (V i) (f i) (g i)

theorem slot_int (u : Cell) (i : Fin 6) : Integrable (slot u i) :=
  Measure.ae_count_iff.mp (memLp_one_iff_integrable.mp (Lp.memLp u)).prod_right_ae i

theorem output_int (a : Kinetic.Packed P C L u) (d : Calibrated) (i : Fin 6) :
    Integrable (output d P u i) := by
  obtain ⟨F,_,h⟩ := raw_continuous P C L d a.nonneg
  exact (slot_int (F u) i).congr (species_ae (h u a) i)

theorem weighted_int (h : Variation.Weight ε weight) (p : 0 < ε) {f g : Space → ℝ}
    (a : Integrable f) (b : Integrable g) :
    Integrable (fun x => weight ‖x‖ * |f x-g x|) := by
  refine (a.sub b).abs.bdd_mul ((h.cont p).comp continuous_norm).aestronglyMeasurable
    (c:=1+(ε^2)⁻¹) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (h.nonneg _)]
  rcases h with rfl | rfl
  · exact (inv_anti₀ (by positivity : 0 < ε^2) (le_add_of_nonneg_right (sq_nonneg ‖x‖))).trans
      (le_add_of_nonneg_left one_pos.le)
  exact le_add_of_nonneg_right (by positivity)

theorem lower (a : Kinetic.Packed P C L u) (b : Kinetic.Packed P C L v)
    (h : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε) (l : ε ≤ 1) :
    ‖u-v‖ ≤ Variation.loss L * gap V (slot u) (slot v) := by
  have j := (memLp_one_iff_integrable.mp (Lp.memLp (u-v))).norm
  rw [fiber_one,integral_prod _ j,integral_count,gap,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [distW,← integral_const_mul]
  apply integral_mono_ae (Measure.ae_count_iff.mp j.prod_right_ae i)
    ((weighted_int (h i) p (slot_int u i) (slot_int v i)).const_mul _)
  filter_upwards [species_ae (Lp.coeFn_sub u v) i,species_ae a.support i,
    species_ae b.support i] with x y t z
  change ‖(u-v : Cell) (i,x)‖ ≤ _
  rw [y,Pi.sub_apply,Real.norm_eq_abs,← mul_assoc,slot,slot]
  by_cases e : x ∈ closedBall (0:Space) L
  · exact le_mul_of_one_le_left (abs_nonneg _) ((h i).lower p l (norm_nonneg _)
      ((mem_closedBall_zero_iff.mp e).trans (by unfold outer; linarith [le_abs_self L])))
  simp [t e,z e]
open Change.Gain

theorem birth_int (a : Kinetic.Packed P C L u) (d : Calibrated) (i : Fin 6) :
    Integrable (Direct.birth d P i u) := by
  obtain ⟨_,_,H,_,h⟩ := Direct.birth_control P d C L a.nonneg
  exact (slot_int (H u) i).congr ((h u a i).mono fun _ e => e.1)

theorem birth_bound (P : Parameters) (d : Calibrated) (C L : ℝ) (pc : 0 ≤ C) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {u v ε weight}, Kinetic.Packed P C L u → Kinetic.Packed P C L v →
      Variation.Weight ε weight → ∀ i,
      distW weight (Direct.birth d P i u) (Direct.birth d P i v) ≤ J * ‖u-v‖ := by
  obtain ⟨A,a,k⟩ := Gain.spatial outlet_alpha (gated d P L pc)
  obtain ⟨B,b,l⟩ := Gain.spatial outlet_neutron (gated d P L pc)
  refine ⟨A+B,add_nonneg a b,?_⟩
  intro u v ε weight m n h i
  unfold distW
  refine le_trans (le_of_eq (integral_congr_ae (show
    (fun x => weight ‖x‖ * |Direct.birth d P i u x - Direct.birth d P i v x|) =ᵐ[volume]
    (fun x => weight ‖x‖ * |born P (rawGate d) i u x - born P (rawGate d) i v x|) from ?_))) ?_
  · filter_upwards [Gain.actual d i m,Gain.actual d i n] with x r s
    rw [r,s]
  by_cases h4 : i = 4
  · have j := Gain.annulus_shift outlet_alpha alpha_annular P (rawGate d) v u h (s:=0) (by simp)
    simp only [add_zero] at j
    simpa [born,Reaction.place,h4] using
      j.trans ((k n m).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right b) (norm_nonneg _)))
  by_cases h5 : i = 5
  · have j := Gain.annulus_shift outlet_neutron neutron_annular P (rawGate d) v u h (s:=0) (by simp)
    simp only [add_zero] at j
    simpa [born,Reaction.place,h5] using
      j.trans ((l n m).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left a) (norm_nonneg _)))
  simp [born,Reaction.place,h4,h5,mul_nonneg (add_nonneg a b) (norm_nonneg _)]

theorem piece (P : Parameters) (d : Calibrated) (C L : ℝ) (pc : 0 ≤ C) (i : Fin 6) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u v ε weight}, Kinetic.Packed P C L u → Kinetic.Packed P C L v →
      Variation.Weight ε weight → 0 < ε →
      distW weight (output d P u i) (output d P v i) ≤
        K * (‖u-v‖ + distW weight (slot u i) (slot v i)) := by
  obtain ⟨J,j,birth⟩ := birth_bound P d C L pc
  obtain ⟨R,_,s⟩ := Kinetic.raw_support P C L pc d
  obtain ⟨F,⟨K,k,_,lip⟩,eq⟩ := Direct.represent d P i C L pc
  have pos := Direct.mkBound_nonneg R
  refine ⟨K*Direct.mkBound R+K+J,by positivity,?_⟩
  intro u v ε weight a b h p
  obtain ⟨hc,mc⟩ := Direct.cap_mass h p R
  have hi := weighted_int h p (slot_int u i) (slot_int v i)
  have hb := weighted_int h p (birth_int a d i) (birth_int b d i)
  have hm := (hc.mul_const ‖u-v‖).add hi
  unfold distW
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (h.nonneg _) (abs_nonneg _))
    ((hm.const_mul K).add hb) ?_).trans ?_
  · filter_upwards [species_ae (s u a) i,species_ae (s v b) i,eq u a,eq v b,
      species_ae a.box i,species_ae b.box i] with x h1 h2 e1 e2 b1 b2
    simp only [Pi.add_apply]
    have w := h.nonneg ‖x‖
    by_cases hx : x ∈ closedBall (0:Space) R
    · have hx' : x ∈ ball (0:Space) (outer R) :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt
          (by unfold outer; linarith [le_abs_self R]))
      rw [Variation.cap,indicator_of_mem hx']
      have l := lip u v x x _ _ ((abs_of_nonneg b1.1).le.trans b1.2)
        ((abs_of_nonneg b2.1).le.trans b2.2)
      rw [sub_self,norm_zero,add_zero,← e1,← e2] at l
      rw [show output d P u i x - output d P v i x =
          Direct.direct d P i u x - Direct.direct d P i v x +
          (Direct.birth d P i u x - Direct.birth d P i v x) by unfold output Direct.direct; ring]
      refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_left l _)) w).trans ?_
      unfold slot
      exact le_of_eq (by ring)
    have hv : 0 ≤ Variation.cap R weight x := indicator_nonneg (fun _ _ => h.nonneg _) _
    simp only [output,h1 hx,h2 hx,sub_self,abs_zero,mul_zero]
    positivity
  rw [integral_add' (hm.const_mul K) hb,integral_const_mul,integral_add' (hc.mul_const _) hi,
    integral_mul_const]
  have dw : 0 ≤ distW weight (slot u i) (slot v i) :=
    integral_nonneg fun x => mul_nonneg (h.nonneg _) (abs_nonneg _)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right mc (norm_nonneg (u-v))) _) k) (birth a b h i)).trans ?_
  unfold distW at dw
  nlinarith [mul_nonneg (mul_nonneg k pos) dw, mul_nonneg j dw,mul_nonneg k (norm_nonneg (u-v))]

/-- M21. The comparison constant works simultaneously for all independent
species weight choices and all regularization scales in (0,1]. -/
theorem raw (P : Parameters) (d : Calibrated) (C L : ℝ) (pc : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ} {V : Fin 6 → ℝ → ℝ} {u v : Cell},
    (∀ i, Variation.Weight ε (V i)) → 0 < ε → ε ≤ 1 →
    Kinetic.Packed P C L u → Kinetic.Packed P C L v →
    gap V (output d P u) (output d P v) ≤ K * gap V (slot u) (slot v) := by
  choose K k estimate using piece P d C L pc
  refine ⟨(∑ i, K i)*(Variation.loss L+1),
    mul_nonneg (Finset.sum_nonneg fun i _ => k i) (by have := loss_pos L; positivity),?_⟩
  intro ε V u v h p l a b
  rw [mul_assoc,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (estimate i a b (h i) p).trans ?_
  rw [add_mul,one_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (lower a b h p l) ?_) (k i)
  exact Finset.single_le_sum (f:=fun j => distW (V j) (slot u j) (slot v j))
    (fun j _ => integral_nonneg (fun _ => mul_nonneg ((h j).nonneg _) (abs_nonneg _)))
    (Finset.mem_univ i)

theorem gap_congr {F G F' G' : Fin 6 → Space → ℝ}
    (a : ∀ i, F i =ᵐ[volume] F' i) (b : ∀ i, G i =ᵐ[volume] G' i) :
    gap V F G = gap V F' G' := by
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [a i,b i] with x j k
  rw [j,k]

/-- Application to any measurable versions of momentum slices and sources.
The common bound is independent of the representatives. -/
theorem representatives (P : Parameters) (d : Calibrated) (C L : ℝ) (pc : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ} {V : Fin 6 → ℝ → ℝ} {u v : Cell}
      {F G Q R : Fin 6 → Space → ℝ},
    (∀ i, Variation.Weight ε (V i)) → 0 < ε → ε ≤ 1 →
    Kinetic.Packed P C L u → Kinetic.Packed P C L v →
    (∀ i, F i =ᵐ[volume] slot u i) → (∀ i, G i =ᵐ[volume] slot v i) →
    (∀ i, Q i =ᵐ[volume] output d P u i) → (∀ i, R i =ᵐ[volume] output d P v i) →
    gap V Q R ≤ K * gap V F G := by
  obtain ⟨K,k,m⟩ := raw P d C L pc
  refine ⟨K,k,?_⟩
  intro ε V u v F G Q R h p l a b f g q r
  rw [gap_congr q r,gap_congr f g]
  exact m h p l a b


theorem slot_gap_cont (h : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε) :
    Continuous (fun x : Cell × Cell => gap V (slot x.1) (slot x.2)) := by
  have norm_slot (w : Cell) (i : Fin 6) : (∫ x, |slot w i x|) ≤ ‖w‖ := by
    have j := (memLp_one_iff_integrable.mp (Lp.memLp w)).norm
    rw [fiber_one,integral_prod _ j,integral_count]
    simpa only [slot, Real.norm_eq_abs] using
      (Finset.single_le_sum (f:=fun i => ∫ x, ‖w (i,x)‖)
        (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ i))
  unfold gap
  refine continuous_finsetSum _ fun i _ => ?_
  suffices Continuous (fun w : Cell => ∫ x, V i ‖x‖ * |slot w i x|) by
    apply (this.comp (continuous_fst.sub continuous_snd)).congr
    intro x
    apply integral_congr_ae
    filter_upwards [species_ae (Lp.coeFn_sub x.1 x.2) i] with y e
    simp only [slot,e,Pi.sub_apply]
  let D := 1+(ε^2)⁻¹
  have d : 0 ≤ D := by unfold D; positivity
  have int (w : Cell) : Integrable (fun x => V i ‖x‖ * |slot w i x|) := by
    simpa only [Pi.zero_apply,sub_zero] using weighted_int (h i) p (slot_int w i)
      (integrable_zero Space ℝ volume)
  refine LipschitzWith.continuous (K:=⟨D,d⟩) (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  rw [Real.dist_eq,dist_eq_norm_sub,← integral_sub (int x) (int y)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_slot (x-y) i) d)
  rw [← integral_const_mul]
  apply integral_mono_ae ((int x).sub (int y)).abs ((slot_int (x-y) i).abs.const_mul D)
  filter_upwards [species_ae (Lp.coeFn_sub x y) i] with z e
  simp only [Pi.sub_apply,slot,e,← mul_sub,abs_mul,abs_of_nonneg ((h i).nonneg _)]
  refine mul_le_mul ?_ (abs_abs_sub_abs_le _ _) (abs_nonneg _) d
  rcases h i with a|a
  · rw [a]
    exact (inv_anti₀ (by positivity : 0 < ε^2) (le_add_of_nonneg_right (sq_nonneg ‖z‖))).trans
      (le_add_of_nonneg_left one_pos.le)
  rw [a]
  exact le_add_of_nonneg_right (by positivity)

theorem measured_slot {X : Type*} [MeasurableSpace X] {σ : Measure X} {u v : X → Cell}
    (h : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε)
    (a : AEStronglyMeasurable u σ) (b : AEStronglyMeasurable v σ) :
    AEStronglyMeasurable (fun x => gap V (slot (u x)) (slot (v x))) σ :=
  (slot_gap_cont h p).comp_aestronglyMeasurable (f:=fun x => (u x,v x)) (a.prodMk b)

/-- Both scalar discrepancies admit measurable versions on arbitrary base
measures. The cell maps need only be strongly measurable almost everywhere,
and the packing conditions are imposed up to base-null sets. -/
theorem measured {X : Type*} [MeasurableSpace X] {σ : Measure X} {u v : X → Cell}
    (d : Calibrated) (pc : 0 ≤ C) (h : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε)
    (a : AEStronglyMeasurable u σ) (b : AEStronglyMeasurable v σ)
    (au : ∀ᵐ x ∂σ, Kinetic.Packed P C L (u x)) (bv : ∀ᵐ x ∂σ, Kinetic.Packed P C L (v x)) :
    AEStronglyMeasurable (fun x => gap V (slot (u x)) (slot (v x))) σ ∧
    AEStronglyMeasurable (fun x => gap V (output d P (u x)) (output d P (v x))) σ := by
  obtain ⟨F,k,r⟩ := raw_continuous P C L d pc
  refine ⟨measured_slot h p a b,?_⟩
  apply (measured_slot h p (u:=F ∘ u) (v:=F ∘ v) (k.comp_aestronglyMeasurable a) (k.comp_aestronglyMeasurable b)).congr
  filter_upwards [au,bv] with x m n
  change gap V (slot (F (u x))) (slot (F (v x))) = _
  apply gap_congr
  · intro i
    exact species_ae (r _ m) i
  · intro i
    exact species_ae (r _ n) i

end Comparison
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
