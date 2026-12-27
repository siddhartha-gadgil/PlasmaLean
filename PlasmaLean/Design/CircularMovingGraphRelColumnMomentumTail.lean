/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentumFlight
public import PlasmaLean.Design.CircularMovingGraphRelMildPath
public import TauCeti.Analysis.ODE.Gronwall.Integrable
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal

/-! # Exterior cutoff and current reality for mild transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup


open Metric
open scoped NNReal

open Mild
namespace MomentumCut

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Field)
  {s t ρ T : ℝ} (P R : ℝ) {g : ℝ → ℝ}
  (c : Continuous g) (b : localBoost q D R T g)
  {F : ℝ → Total → Total} {K : ℝ≥0} {x₀ : Total} {f : ℝ → Total}

include c b in
theorem local_carry (hr : 0 ≤ ρ) (ps : 0 ≤ s) (h : s ≤ t) (ht : t ≤ T) (w : Total)
    (space : ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 (R+s) → w z = 0) :
    ‖tail 0 (radius P g t) (carry (transport m q pm D H 1) ρ s t w)‖ ≤ ‖tail 0 (radius P g s) w‖ := by
  let U := transport m q pm D H 1 s t
  let w' := w - tail 0 (radius P g s) w
  have off : ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 (R+s) → w' z = 0 := by
    filter_upwards [space,tail_ae 0 (radius P g s) w,Lp.coeFn_sub w (tail 0 (radius P g s) w)]
      with z a i j hz
    unfold w'
    rw [j,Pi.sub_apply,i,a hz]
    by_cases l : z ∈ outside 0 (radius P g s) <;> simp [l,a hz]
  have j : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 (radius P g t) → U w' z = 0 := by
    filter_upwards [transport_ae m q pm D H 1 s t w', (preserves m q pm D H t s).quasiMeasurePreserving.ae off,
      (preserves m q pm D H t s).quasiMeasurePreserving.ae (remove_tail 0 (radius P g s) w)]
      with z e off u hz
    rw [show U = transport m q pm D H 1 s t from rfl,e,Function.comp_apply]
    by_cases inside : (run m q pm D H t s z).1 ∈ closedBall 0 (R+s)
    case neg => exact off inside
    apply u
    intro j
    rw [mem_closedBall,dist_zero_right] at j hz
    have k := local_radius m q pm D H P R c b ps h ht _ j inside
    simp only [run,Prod.mk.eta,Driver.compose,Driver.start] at k
    exact hz k
  unfold U w' at j
  have eq := (tail_zero _ _ _).mpr j
  rw [map_sub,map_sub,sub_eq_zero] at eq
  rw [carried,map_smul,norm_smul,eq]
  have b : ‖WaveZone.survival ρ t s‖ ≤ 1 := by
    rw [WaveZone.survival,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    nlinarith
  refine (mul_le_of_le_one_left (norm_nonneg _) b).trans ?_
  exact (tail_le 0 (radius P g t) (U (tail 0 (radius P g s) w))).trans_eq (U.norm_map _)

include c b in
theorem local_inequality (hr : 0 ≤ ρ) (gain : Gain F K T)
    (loc : ∀ s ∈ Icc 0 T, ∀ w : Total, ‖tail 0 (radius P g s) (F s w)‖ ≤ K * ‖tail 0 (radius P g s) w‖)
    (start : ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 R → x₀ z = 0)
    (space : ∀ s ∈ Icc 0 T, ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 (R+s) → F s (f s) z = 0)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → x₀ z = 0)
    (u : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T) :
    ‖tail 0 (radius P g t) (f t)‖ ≤ 0 + K * ∫ s in (0:ℝ)..t, ‖tail 0 (radius P g s) (f s)‖ := by
  have ct := ((streaming m q pm D H).carry_cont ρ).comp
    (continuous_id.prodMk (continuous_const (y:=t) |>.prodMk (gain.along u.cont)))
  simp only [Function.comp_def, id_eq] at ct
  have i := ct.intervalIntegrable (μ := volume) 0 t
  rw [u.equation t ht,map_add,← (tail 0 (radius P g t)).intervalIntegral_comp_comm i]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := local_carry m q pm D H P R c b hr le_rfl ht.1 ht.2 x₀ (by simpa using start)
    rwa [show radius P g 0 = P by simp [radius],(tail_zero _ _ _).mpr off,norm_zero] at h
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _
    (((tail_joint 0 (radius P g) (radius_cont P c) u.cont).const_mul (K:ℝ)).intervalIntegrable ..)
  exact ae_of_all _ fun s hs =>
    (local_carry m q pm D H P R c b hr hs.1.le hs.2 ht.2 _
      (space s ⟨hs.1.le,hs.2.trans ht.2⟩)).trans
      (loc s ⟨hs.1.le,hs.2.trans ht.2⟩ (f s))

include c b in
theorem local_tail (hr : 0 ≤ ρ) (gain : Gain F K T)
    (loc : ∀ s ∈ Icc 0 T, ∀ w : Total, ‖tail 0 (radius P g s) (F s w)‖ ≤ K * ‖tail 0 (radius P g s) w‖)
    (start : ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 R → x₀ z = 0)
    (space : ∀ s ∈ Icc 0 T, ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 (R+s) → F s (f s) z = 0)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → x₀ z = 0)
    (u : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 (radius P g t) → f t z = 0 := by
  have e : ∀ s ∈ Icc 0 T, ‖tail 0 (radius P g s) (f s)‖ ≤
      0 + K * ∫ r in (0:ℝ)..s, ‖tail 0 (radius P g r) (f r)‖ :=
    fun _ hs => local_inequality m q pm D H P R c b hr gain loc start space off u hs
  have z := TauCeti.le_mul_exp_of_le_add_mul_integral
    (tail_joint 0 (radius P g) (radius_cont P c) u.cont).continuousOn.integrableOn_Icc K.val_nonneg
    ((ae_restrict_mem measurableSet_Icc).mono e) ht (e t ht)
  rw [zero_mul] at z
  exact (tail_zero _ _ _).mp (norm_le_zero_iff.mp z)

end MomentumCut
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
