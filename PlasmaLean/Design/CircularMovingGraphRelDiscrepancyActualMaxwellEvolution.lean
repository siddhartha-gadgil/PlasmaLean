/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellTransfer

/-! # Electric and magnetic evolution on the observation cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {P : Put} {X Y : Reader} {φ : ℝ × Space → ℝ} {t : ℝ} {D : Set Space}
    {E B J : Spacetime → Space} {E₀ Eₜ : Space → Space}

theorem compactify (k : IsCompact D) (a : Compact t D φ) :
    ∃ ψ : ℝ × Space → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
      ∀ s ∈ Icc 0 t, ∀ x, ψ =ᶠ[𝓝 (s,x)] φ := by
  obtain ⟨ζ,d,l,h⟩ := spacetime_plateau t k
  refine ⟨ζ*φ,d.mul (a.smooth.of_le (by simp)),l.mul_right,?_⟩
  intro s hs x
  by_cases p : x ∈ D
  · filter_upwards [h (s,x) ⟨hs,p⟩] with y e
    rw [Pi.mul_apply,e,one_mul]
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (a.support s hs x p)] with y e
  rw [Pi.mul_apply,e]
  simp

def vect (e : Space) (φ : ℝ × Space → ℝ) (x : ℝ × Space) := φ x • e

theorem vect_dt (c : ContDiff ℝ 1 φ) (e : Space) (x : ℝ × Space) :
    dt (vect e φ) x = dt φ x • e := by
  unfold dt vect
  rw [fderiv_smul_const (c.differentiable one_ne_zero x)]
  rfl

theorem vect_action (c : ContDiff ℝ 1 φ) (e : Space) (E B J : Spacetime → Space)
    (z : Spacetime) :
    response E B J e φ z = action (vect e φ) z.fst z.snd (E z) (B z) (J z) := by
  have m : ContDiff ℝ 1 (fun x => φ (z.fst,x)) := c.comp₂ contDiff_const contDiff_id
  have y : (⟪E z,e⟫,cross e (B z)) =
      ⟪E z,e⟫ • ((1:ℝ),(0:Space)) + (0,cross e (B z)) := by simp
  rw [response,action,vect_dt c,
    show (fun x => vect e φ (z.fst,x)) = vector (fun x => φ (z.fst,x)) e from rfl,
    vector_curl m,space_deriv c,inner_smul_right,vect,inner_smul_right,y,map_add,map_smul,
    smul_eq_mul,dt,mul_comm _ ⟪E z,e⟫]

theorem Represents.evolution (r : Represents t D X Y E B J E₀ Eₜ)
    (h : Signed P X Y) (p : 0 ≤ t) (d : IsCompact D)
    (a : Integrable E (tube t D)) (b : Integrable B (tube t D)) (j : Integrable J (tube t D)) :
    Evolution t D E B J E₀ Eₜ := by
  intro φ m e
  obtain ⟨ψ,c,l,g⟩ := compactify d m
  have n : ContDiff ℝ 1 ψ := c.of_le (by norm_num)
  have y (U : Space → Space) (s : ℝ) (hs : s ∈ Icc 0 t) :
      face U e φ s = ∫ x, ⟪U x,vect e ψ (s,x)⟫ := by
    apply integral_congr_ae
    filter_upwards with x
    rw [vect,(g s hs x).self_of_nhds,inner_smul_right]
  have z : response E B J e φ =ᵐ[tube t D] response E B J e ψ := by
    filter_upwards [ae_restrict_mem (section_meas t d.measurableSet)] with x hx
    have u := g x.fst (Ioo_subset_Icc_self hx.1) x.snd
    rw [response,response,u.self_of_nhds,u.fderiv_eq]
  rw [y _ t (right_mem_Icc.mpr p),y _ 0 (left_mem_Icc.mpr p),integral_congr_ae z]
  refine r.transfer h p d (n.smul contDiff_const) (l.smul_right (f' := fun _ => e)) ?_
    ((response_int d m.smooth e a b j).congr z) (vect_action n e E B J)
  intro s hs x hx
  have q := m.support s hs x hx
  change vect e ψ (s,x) = _ ∧ dt (vect e ψ) (s,x) = _
  rw [vect_dt n]
  simp [vect,dt,(g s hs x).self_of_nhds,(g s hs x).fderiv_eq,
    image_eq_zero_of_notMem_tsupport q,fderiv_of_notMem_tsupport ℝ q]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
