/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedTensor

/-! # Pointwise separated light probes on a bounded patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Rel.Kernel.Local.Reaction Column.Change.Wedge.Remove
variable {t R : ℝ} {D : Set Space} {χ : Space → ℝ}
    {m : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {F Q F' Q' : Slots ℝ} {G G' : Slots Space} {init : Space → Cell}
    {K : Space → ℝ} {b : Symbol} {a : Space} {r : ℝ}

theorem tensor_ray (cc : ContDiff ℝ 2 χ) (cp : IsCompact D)
    (sub : ball a (r+t) ⊆ D) (sn : SmoothNormal m b)
    (ck : ContDiff ℝ 2 K) (sk : tsupport K ⊆ ball a r) (w : Ray) (R : ℝ) :
    ∃ (j : Species.Momentum → ℝ) (ψ : ℝ × Space → ℝ), Kinetic.Probe j ∧
      ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ (∀ x, ψ (t,x) = 0) ∧
      (∀ z, z.1 ∈ Icc 0 t → ψ z ≠ 0 → z.2 ∈ D ∩ Function.support χ) ∧
      ∀ i, ∀ᵐ y ∂phaseMeasure t R D, Column.tensor ψ j i =ᶠ[𝓝 (unpack y)]
        restrictTest χ (rayTest K t w (Retarded.multiplier m b w)) i := by
  obtain ⟨ζ,u,k,l⟩ := spacetime_plateau t cp
  let J : Species.Momentum → ℝ := Function.uncurry (Retarded.multiplier m b w)
  let j := Kinetic.truncate (R+1) J
  let ψ := fun z : ℝ × Space => ζ z * (χ z.2 * ((t-z.1) * K (z.2 - (t-z.1) • (w:Space))))
  refine ⟨j,ψ,Kinetic.truncate_probe _ (sn w),?_,k.mul_right,?_,?_,?_⟩
  · unfold ψ; fun_prop
  · intro x; simp [ψ]
  · intro z p nz
    obtain ⟨a₁,b₁⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).2
    refine ⟨sub ?_,a₁⟩
    have y := sk (subset_tsupport K (mul_ne_zero_iff.mp b₁).2)
    rw [mem_ball] at y ⊢
    apply lt_of_le_of_lt (dist_triangle z.2 (z.2 - (t-z.1) • (w:Space)) a)
    rw [dist_eq_norm,sub_sub_cancel,norm_smul,ray_norm,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.2)]
    linarith [p.1]
  intro i
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (section_meas t cp.measurableSet)),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_closedBall)] with y h p
  have d : Continuous (fun z : Domain => (z.1,z.2.1)) := by fun_prop
  have f : Continuous (fun z : Domain => z.2.2) := by fun_prop
  have q := (l (y.1.fst,y.1.snd) ⟨Ioo_subset_Icc_self h.1,h.2⟩).comp_tendsto
    (d.tendsto (unpack y))
  have r := (f.tendsto (unpack y)).eventually
    (isOpen_ball.mem_nhds (closedBall_subset_ball (lt_add_one R) p))
  filter_upwards [q,r] with z e₁ e₂
  change ζ (z.1,z.2.1) = 1 at e₁
  have e₃ : j (i,z.2.2) = J (i,z.2.2) := Kinetic.truncate_eq _ (ball_subset_closedBall e₂)
  simp only [Column.tensor,ψ,e₁,e₃,one_mul,J,Function.uncurry,restrictTest,rayTest,mul_assoc]

theorem TensorLaw.balance (h : TensorLaw t R D m rate F Q G χ init)
    (h' : TensorLaw t R D m rate F' Q' G' χ init)
    (cc : ContDiff ℝ 2 χ) (cp : IsCompact D)
    (zero : ∀ i, ∀ᵐ y ∂phaseMeasure t R D, F i y ≠ F' i y → fderiv ℝ χ y.1.snd = 0)
    (pm : ∀ i, 0 < m i) (e : Smooth b) (sn : SmoothNormal m b)
    (sub : ball a (r+t) ⊆ D)
    (ck : ContDiff ℝ 2 K) (sk : tsupport K ⊆ ball a r) :
    Balance t R D m rate (restrictSlots χ (F-F')) (restrictSlots χ (Q-Q'))
      (restrictSlots χ (G-G')) b K := by
  intro w
  obtain ⟨j,ψ,hj,c,k,v,d,e'⟩ := tensor_ray cc cp sub sn ck sk w R
  obtain ⟨it,eq⟩ := h.sub h' hj c k v d
  let φ := rayTest K t w (Retarded.multiplier m b w)
  have ae (i : Fin 6) :
      equation m rate (F-F') (Q-Q') (G-G') (Column.tensor ψ j) i =ᵐ[phaseMeasure t R D]
      equation m rate (restrictSlots χ (F-F')) (restrictSlots χ (Q-Q'))
        (restrictSlots χ (G-G')) φ i := by
    filter_upwards [zero i,e' i] with y a₁ a₂
    exact (equation_local (φ:=Column.tensor ψ j) (ψ:=restrictTest χ φ) m rate _ _ _ a₂).trans
      (restrict_equation m rate _ _ _ φ i y cc (ray_two pm e ck _ _ i)
        (fun v => a₁ (sub_ne_zero.mp v)))
  exact ⟨fun i => (it i).congr (ae i),
    (Finset.sum_congr rfl (fun i _ => integral_congr_ae (ae i).symm)).trans eq⟩
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
