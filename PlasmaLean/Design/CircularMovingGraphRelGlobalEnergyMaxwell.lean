/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyParticle

/-! # Global Maxwell energy convergence on the occupied phase cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

namespace Sample
open MaxwellGroup.Kernel

theorem source_converges {X : Type*} [MeasurableSpace X] {σ : Measure X}
    [IsFiniteMeasure σ] {F : ℕ → X → Current} {J : X → MaxwellGroup.State}
    {K : ℕ → MaxwellGroup.Kernel} {h : ℕ → ℝ} {R C : ℝ}
    (pk : ∀ n, (K n).UnitAt (h n)) (thin : Tendsto h atTop (𝓝 0))
    (m : ∀ n, AEStronglyMeasurable (F n) σ)
    (b : ∀ n, ∀ᵐ t ∂σ, ∀ᵐ x, x ∈ ball 0 R → ‖F n t x‖ ≤ C)
    (off : ∀ᶠ n in atTop, ∀ᵐ t ∂σ, ∀ᵐ x, x ∉ ball 0 R → F n t x = 0)
    (l : ∀ᵐ t ∂σ, ∀ᵐ x, Tendsto (fun n => F n t x) atTop (𝓝 (J t x))) :
    Tendsto (fun n => ∫ t, ‖(K n).source (F n t) - J t‖ ∂σ) atTop (𝓝 0) := by
  obtain ⟨V,i,e,a,u⟩ := Current.time_limit 0 R C m b
    (j := fun t => ⇑(J t)) (l.mono fun _ q => q.mono fun _ w _ => w)
  have j : V =ᵐ[σ] J := by
    filter_upwards [l,e,ae_all_iff.mpr (fun n => ae_all_iff.mpr
      (fun hn : ∀ᵐ t ∂σ, ∀ᵐ x, x ∉ ball 0 R → F n t x = 0 => hn))] with t g eq d
    apply Lp.ext
    filter_upwards [eq,g,ae_all_iff.mpr (fun n => ae_all_iff.mpr (d n))] with x y w q
    rw [y]
    by_cases hx : x ∈ ball (0:Space) R
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx]
    exact tendsto_nhds_unique tendsto_const_nhds (w.congr' (off.mono fun n hn => q n hn hx))
  have z := u.add (error_limit pk thin i)
  rw [zero_add] at z
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ z
  filter_upwards [off] with n o
  rw [← integral_add (a n) ((pk n).int_error i)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((a n).add ((pk n).int_error i)) ?_
  filter_upwards [o,b n,j] with t d c y
  have g : ⇑(F n t) =ᵐ[volume] ⇑(Current.state 0 R C (F n t)) := by
    filter_upwards [d,Current.state_eq 0 R C c,Current.state_ae 0 R C (F n t)] with x q s p
    by_cases hx : x ∈ ball (0:Space) R
    · exact s hx
    rw [q hx,p,Current.restrict,indicator_of_notMem hx]
  rw [← y,(K n).source_eq_blend g]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((K n).blend (V t)) _).trans ?_
  rw [← blend_sub]
  exact add_le_add ((K n).blend_le _ (pk n)) le_rfl

theorem forced_uniform {U : ℕ → MaxwellGroup.State} {V : MaxwellGroup.State}
    {G : ℕ → ℝ → MaxwellGroup.State} {J : ℝ → MaxwellGroup.State} {T : ℝ}
    (c : ∀ n, IntervalIntegrable (G n) volume 0 T) (b : IntervalIntegrable J volume 0 T)
    (hv : Tendsto U atTop (𝓝 V))
    (hf : Tendsto (fun n => ∫ s in Ioc (0:ℝ) T, ‖G n s - J s‖) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n t => forced (U n) (G n) t)
      (forced V J) atTop (Icc 0 T) := by
  have d := (hv.dist (tendsto_const_nhds (x:=V))).add hf
  rw [dist_self,zero_add] at d
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε pe
  filter_upwards [d.eventually (gt_mem_nhds pe)] with n e t ht
  have h := ht.1.trans ht.2
  have y : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le h]
    exact Icc_subset_Icc_right ht.2
  rw [dist_comm,dist_eq_norm,forced_difference ((c n).mono_set y) (b.mono_set y),
    forced,interaction,(MaxwellGroup.free t).norm_map]
  refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ e)
  rw [dist_eq_norm]
  refine add_le_add le_rfl ((intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_)
  simp only [LinearIsometry.norm_map,intervalIntegral.integral_of_le ht.1]
  exact integral_mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)
    (ae_of_all _ fun _ => norm_nonneg _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp ((c n).sub b).norm)

end Sample
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
