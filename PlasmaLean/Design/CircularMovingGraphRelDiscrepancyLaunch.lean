/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventoryBounds
public import PlasmaLean.Design.CircularMovingGraphRelColumnPrepareFits
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyKato
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitParticles
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCompact

/-! # Local convergence of the absolute initial comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
namespace Discrepancy.Comparison
open Sample Transport GraphMetric.PlanarCap

variable {A : ℝ} {φ χ : Weight} {w : ℕ → Total} {center : ℕ → Space}
    {F : ℕ → Profile} {V : Species.Phase → ℝ}

theorem launch_limit (p : Probe A φ) (h : Test χ)
    (at0 : ∀ n, At (center n) (w n) (F n))
    (sq : ∀ n, MemLp (⇑(w n)) 2 Species.ν)
    (loc : ∀ r, MemLp V 2 (Species.ν.restrict (ball 0 r ×ˢ univ)))
    (lim : ∀ r, Tendsto (fun n => ∫ y in ball (0:Space) r ×ˢ univ,
      ‖w n (GraphMetric.PlanarCap.shifted (center n) y) - V y‖^2 ∂Species.ν) atTop (𝓝 0)) :
    Tendsto (fun n => launch φ χ (F n)) atTop
      (𝓝 (initialMoment φ (fun y => |V y - eval χ 0 y|))) := by
  obtain ⟨r,o,e⟩ := initial_support p.test
  obtain ⟨_,_,m⟩ := initial_support h
  let U := ball (0:Space) r ×ˢ (univ : Set Species.Momentum)
  let G (n : ℕ) := (⇑(w n)) ∘ GraphMetric.PlanarCap.shifted (center n)
  have a (u : Species.Phase → ℝ) :
      initialMoment φ u = ∫ y in U, u y * eval φ 0 y ∂Species.ν :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      fun y l => by rw [o y l,mul_zero]).symm
  have l (n : ℕ) : launch φ χ (F n) =
      initialMoment φ (fun y => |G n y - eval χ 0 y|) := by
    symm
    apply total_eq (((sq n).comp_measurePreserving (shift_mp (center n))).sub m
      |>.norm |>.integrable_mul e) 0
    filter_upwards [at0 n] with x hx
    intro i
    filter_upwards [hx i] with p hp
    simp [GraphMetric.PlanarCap.shifted,add_comm (center n),hp,eval,Real.norm_eq_abs]
  simp_rw [l,a]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have d := (lim r).sqrt.mul_const (Real.sqrt (∫ y in U, ‖eval φ 0 y‖^2 ∂Species.ν))
  rw [Real.sqrt_zero,zero_mul] at d
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) d
  have f := ((sq n).comp_measurePreserving (shift_mp (center n))).restrict U
  have v := e.restrict U
  have k := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Species.ν.restrict U)
    Real.HolderConjugate.two_two (f := fun y => ‖G n y - V y‖) (g := fun y => ‖eval φ 0 y‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa [G] using (f.sub (loc r)).norm) (by simpa using v.norm)
  have fi : Integrable (fun y => |G n y - eval χ 0 y| * eval φ 0 y) (Species.ν.restrict U) := (f.sub (m.restrict U)).norm.integrable_mul v
  have gi : Integrable (fun y => |V y - eval χ 0 y| * eval φ 0 y) (Species.ν.restrict U) := ((loc r).sub (m.restrict U)).norm.integrable_mul v
  rw [← integral_sub fi gi]
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at k
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ k)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((f.sub (loc r)).norm.integrable_mul v.norm)
  filter_upwards with y
  simp only [← sub_mul,norm_mul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simpa only [Real.norm_eq_abs,sub_sub_sub_cancel_right] using!
    abs_norm_sub_norm_le (G n y - eval χ 0 y) (V y - eval χ 0 y)

open Column.Change.Translate
open Column Column.Sheet Column.Change Rel.Kernel Rel.Kernel.Local.Reaction

variable (c : Coordinates) {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {J K : Set Space} {rate : Fin 6 → ℝ}
    {b : ScalePath} {X : ℕ → Weight}

theorem launch_seed (law : c.CompactLaw r Q (J ×ˢ K) rate b X)
    (p : Probe A φ)
    (loc : ∀ r, MemLp V 2 (Species.ν.restrict (ball 0 r ×ˢ univ)))
    (s : ∀ i, tsupport (φ i) ⊆ univ ×ˢ (J ×ˢ K))
    (match0 : ∀ᵐ x : Space, x ∈ J → ∀ i, ∀ᵐ y : Space, y ∈ K →
      V (x,i,y) = seedProfile l r₀ Z i (c.reduced (x,y))) :
    Tendsto (fun n => initialMoment φ (fun y => |V y - eval (X n) 0 y|)) atTop (𝓝 0) := by
  let a := volume.restrict (J ×ˢ K)
  let f := fun i n (y : Point) =>
    |X n i (0,y) - seedProfile l r₀ Z i (c.reduced y)| * φ i (0,y)
  have h (i) : (∀ n, Integrable (f i n) a) ∧
      Tendsto (fun n => ∫ y, f i n y ∂a) atTop (𝓝 0) := by
    obtain ⟨C,g⟩ := (p.compact i).exists_bound_of_continuous (p.smooth i).continuous
    have j := law.initial i
    have m : Continuous (fun y : Point => φ i (0,y)) :=
      (p.smooth i).continuous.comp (continuous_const.prodMk continuous_id)
    refine ⟨fun n => (j.finite n).abs.mul_bdd m.aestronglyMeasurable
      (ae_of_all _ (fun y => g (0,y))),?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have t := j.limit.mul_const C
    rw [zero_mul] at t
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le ((j.finite n).abs.mul_const C)
    filter_upwards with y
    unfold f; rw [norm_mul,Real.norm_eq_abs,abs_abs]
    exact mul_le_mul_of_nonneg_left (g _) (abs_nonneg _)
  have h' (i n) : Integrable (f i n) volume := by
    exact (show IntegrableOn (f i n) (J ×ˢ K) volume from (h i).1 n).integrable_of_forall_notMem_eq_zero
      fun y hy => by unfold f; rw [image_eq_zero_of_notMem_tsupport
        (show ((0:ℝ),y) ∉ tsupport (φ i) from fun a => hy (s i a).2),mul_zero]
  have t := tendsto_finsetSum Finset.univ (fun i _ => (h i).2)
  simp only [Finset.sum_const_zero] at t
  apply t.congr
  intro n
  have eq (i) : (∫ y, f i n y ∂a) = ∫ x, ∫ y, f i n (x,y) := by
    rw [← integral_prod _ (by rw [← Measure.volume_eq_prod]; exact h' i n),← Measure.volume_eq_prod]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      fun y hy => by unfold f; rw [image_eq_zero_of_notMem_tsupport
        (show ((0:ℝ),y) ∉ tsupport (φ i) from fun a => hy (s i a).2),mul_zero]
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun i _ => (show Integrable (f i n) (volume.prod volume)
    by rw [← Measure.volume_eq_prod]; exact h' i n).integral_prod_left)]
  have tx : Test (X n) := by
    obtain ⟨S,k,u⟩ := law.support
    exact ⟨fun i => (law.regular n i).continuous,fun i =>
      HasCompactSupport.of_support_subset_isCompact k
        ((subset_tsupport _).trans (u n i))⟩
  have int := initial_integrable p.test (G := fun y => |V y - eval (X n) 0 y|)
    (fun r => ((loc r).sub ((initial_support tx).choose_spec.2.restrict _)).norm)
  symm
  apply total_eq int 0
  filter_upwards [match0] with x hx
  intro i
  have h : ∀ᵐ y : Space, x ∈ J → y ∈ K → V (x,i,y) = seedProfile l r₀ Z i (c.reduced (x,y)) := by
    by_cases j : x ∈ J
    · exact (hx j i).mono fun _ a _ => a
    exact ae_of_all _ fun _ hj => (j hj).elim
  filter_upwards [h] with y hy
  simp only [add_zero,eval,f]
  by_cases a : (x,y) ∈ J ×ˢ K
  · rw [hy a.1 a.2,abs_sub_comm]
  rw [image_eq_zero_of_notMem_tsupport
    (show ((0:ℝ),x,y) ∉ tsupport (φ i) from fun b => a (s i b).2),mul_zero,mul_zero]

variable {α : Preparation} {κ : ℝ} (x : Zone α κ 1) (y : Zone α κ 0.9)

theorem plasma_rotate {N : ℝ} (z : Zone α κ N) (e : ℝ) (i : Fin 6) (v : Space) :
    (plasmaSeed z e).val (i,c.O v) = distribution z N (i,v) := by
  let p := inventory z
  have cont : Continuous (Pulse.Exterior.value p.profile 0) :=
    p.joint.comp (continuous_const.prodMk continuous_id)
  have j := p.cell_ae 0
  rw [p.origin e] at j
  have a := Measure.eq_of_ae_eq ((seedCell_ae _).symm.trans j) (plasmaSeed z e).cont cont
  change (plasmaSeed z e).val (i,c.O v) = (plasmaSeed z e).val (i,v)
  rw [a]
  exact congrArg (N * ·) ((p i).radial 0 _ _ (c.O.norm_map v))

theorem inner_match (e : ℝ) {I : Set Space}
    (side : ∀ᵐ u : Space, u ∈ J → (u ∈ I ↔ c.axial u < 0))
    (width : ∀ u ∈ J, |c.axial u| ≤ Z) (K : Set Space) :
    ∀ᵐ u : Space, u ∈ J → ∀ i, ∀ᵐ v : Space, v ∈ K →
      particles x y 1 I univ (u,i,v) =
        seedProfile (plasmaSeed x e) (plasmaSeed y e) Z i (c.reduced (u,v)) := by
  filter_upwards [side] with u h hu i
  filter_upwards with v _
  simp [particles,seedProfile,Coordinates.reduced,width u hu,h hu,plasma_rotate]

theorem outer_match (e : ℝ) {I : Set Space}
    (side : ∀ᵐ u : Space, u ∈ J → (u ∈ I ↔ c.axial u < 0))
    (width : ∀ u ∈ J, |c.axial u| ≤ Z) (K : Set Space) :
    ∀ᵐ u : Space, u ∈ J → ∀ i, ∀ᵐ v : Space, v ∈ K →
      particles x y 1 ∅ I (u,i,v) =
        seedProfile (plasmaSeed y e) (vacuumSeed (charges e)) Z i (c.reduced (u,v)) := by
  filter_upwards [side] with u h hu i
  filter_upwards with v _
  simp [particles,seedProfile,Coordinates.reduced,width u hu,h hu,plasma_rotate,vacuumSeed]

theorem aligned_side {v w : Space} (align : ∀ x, c.axial x = -⟪v,w+x⟫) (J : Set Space) :
    ∀ᵐ u : Space, u ∈ J → (u ∈ insidePlane v w ↔ c.axial u < 0) :=
  ae_of_all _ fun u _ => by simp [insidePlane,align]

theorem launch_iterated {I O : Set Space} {M₀ : ℝ} (law : c.CompactLaw r Q (J ×ˢ K) rate b X)
    (p : Probe A φ) (s : ∀ i, tsupport (φ i) ⊆ univ ×ˢ (J ×ˢ K))
    (m : MeasurableSet I) (o : MeasurableSet O)
    (match0 : ∀ᵐ u : Space, u ∈ J → ∀ i, ∀ᵐ v : Space, v ∈ K →
      particles x y 1 I O (u,i,v) = seedProfile l r₀ Z i (c.reduced (u,v)))
    (at0 : ∀ n, At (center n) (w n) (F n))
    (box : ∀ n, Box M₀ (w n))
    (lim : ∀ a ρ, Tendsto (fun n => ∫ u in ball a ρ ×ˢ univ,
      ‖w n (GraphMetric.PlanarCap.shifted (center n) u) - particles x y 1 I O u‖^2 ∂Species.ν)
        atTop (𝓝 0)) :
    ∃ j : ℕ → ℝ, Tendsto j atTop (𝓝 0) ∧
      ∀ k, Tendsto (fun n => launch φ (X k) (F n)) atTop (𝓝 (j k)) := by
  have loc := initial_particles x y 1 m o
  refine ⟨_,launch_seed c r law p loc s match0,fun k => ?_⟩
  have tx : Test (X k) := by
    obtain ⟨S,g,h⟩ := law.support
    exact ⟨fun i => (law.regular k i).continuous,fun i =>
      HasCompactSupport.of_support_subset_isCompact g
        ((subset_tsupport _).trans (h k i))⟩
  exact launch_limit p tx at0 (fun n => initial_square (box n)) loc (lim 0)

end Discrepancy.Comparison
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
