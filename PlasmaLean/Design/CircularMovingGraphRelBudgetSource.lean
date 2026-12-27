/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBudgetWork

/-! # Kinetic balances on the actual smoothed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse

theorem moment_int {φ : Weight} (c : ∀ i, Continuous (φ i)) {t : ℝ} {w : Total}
    {C : Set (ℝ × Point)} (cp : IsCompact C)
    (s : ∀ᵐ z ∂ν, (t,z.1,z.2.2) ∉ C → w z = 0) :
    Integrable (fun z => w z * eval φ t z) ν := by
  choose d b using fun i => cp.exists_bound_of_continuousOn (c i).continuousOn
  have j : Continuous (eval φ t) := by
    rw [continuous_iff_continuousAt]
    intro z
    have v := (c z.2.1).comp (show Continuous (fun y : Phase => (t,y.1,y.2.2)) by fun_prop)
    exact v.continuousAt.congr
      (((continuous_snd.fst : Continuous (fun y : Phase => y.2.1)).continuousAt.eventually
        ((isOpen_discrete {z.2.1}).mem_nhds rfl)).mono fun y h => by
          simp only [eval,show y.2.1 = z.2.1 from h,Function.comp_apply])
  apply ((L1.integrable_coeFn w).norm.mul_const ‖d‖).mono'
    ((L1.integrable_coeFn w).aestronglyMeasurable.mul j.aestronglyMeasurable)
  filter_upwards [s] with z hz
  by_cases q : (t,z.1,z.2.2) ∈ C
  · rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left ((b z.2.1 _ q).trans
      ((le_abs_self _).trans (norm_le_pi_norm d z.2.1))) (norm_nonneg _)
  simp [hz q]

open RelJump

theorem generator_zero {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i))
    (δ : ℝ) (w : Total) (g : Phase → ℝ)
    (e : ∀ k z, g ((multi h δ).phase k z) = g z)
    (i : Integrable (fun z => w z * g z) ν) :
    Integrable (fun z => (multi h δ).generator 1 δ w z * g z) ν ∧
    (∫ z, (multi h δ).generator 1 δ w z * g z ∂ν) = 0 := by
  let F k := (fun z => w z * g z) ∘ (multi h δ).phase k
  have b (k) : Integrable (F k) ν :=
    (((multi h δ).mp k).integrable_comp i.aestronglyMeasurable).mpr i
  have j : (fun z => (multi h δ).generator 1 δ w z * g z) =ᵐ[ν]
      fun z => ((∑ k, F k z)/6-w z*g z)/δ := by
    filter_upwards [(multi h δ).generator_ae 1 δ w] with z hz
    simp only [hz,F,Function.comp_apply,e,← Finset.sum_mul]
    ring
  have l (k) : ∫ z, F k z ∂ν = ∫ z, w z * g z ∂ν := by
    have d := integral_map ((multi h δ).mp k).measurable.aemeasurable
      (f:=fun z => w z * g z) (by rw [((multi h δ).mp k).map_eq];exact i.aestronglyMeasurable)
    rw [((multi h δ).mp k).map_eq] at d
    exact d.symm
  have a := (integrable_finsetSum _ (fun k (_ : k ∈ Finset.univ) => b k)).div_const 6
  refine ⟨((a.sub i).div_const δ).congr j.symm,?_⟩
  rw [integral_congr_ae j,integral_div,integral_sub a i,integral_div,
    integral_finsetSum _ (fun k _ => b k)]
  simp [l,Turn,Fintype.card_prod]

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)

include r

theorem radial_source {φ : Weight} (c : ∀ i, Continuous (φ i))
    (rad : ∀ i t x y z, ‖y‖ = ‖z‖ → φ i (t,x,y) = φ i (t,x,z)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    moment φ t (a.net h δ t (f t)) = moment φ t (a.spatial t (f t) - ρ • f t) := by
  obtain ⟨C,cp,s⟩ := r.support
  have n := moment_int c (w := a.net h δ t (f t)) (t:=t) cp
    ((s t ht).mono fun _ e j => (e j).2)
  have j := moment_int c (w := f t) (t:=t) cp ((s t ht).mono fun _ e j => (e j).1)
  obtain ⟨b,d⟩ := generator_zero h δ (f t) _ (fun k z =>
    rad z.2.1 t z.1 _ _ (multi_norm h δ k z)) j
  unfold moment
  rw [← sub_zero (∫ z, a.net h δ t (f t) z * eval φ t z ∂ν),← d,← integral_sub n b]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (a.spatial t (f t) - ρ • f t)
    ((multi h δ).generator 1 δ (f t))] with z e
  rw [Source.net,a.split,e,Pi.add_apply,add_mul,add_sub_cancel_right]

theorem energy_reaction (t : Window T) :
    ‖u t‖^2/2 + moment (energy m) t (f t) =
      ‖u₀‖^2/2 + moment (energy m) 0 x₀ +
        ∫ v in (0:ℝ)..t.val, moment (energy m) v (a.spatial v (f v) - ρ • f v) := by
  rw [r.energy_budget]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le t.property.1] at hv
  exact r.radial_source (fun i => (smooth_energy m pm i).continuous)
    (fun _ _ _ _ _ e => by simp [energy,Collision.H,e]) (Icc_subset_Icc_right t.property.2 hv)

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
