/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedBill

/-! # Axial restriction of the signed kinetic equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Column.Sheet Column.Change.Wedge.Remove
variable {m : Fin 6 → ℝ} {b : Symbol} {K χ : Space → ℝ}
    {t R : ℝ} {D : Set Space} {rate : Fin 6 → ℝ → ℝ}
    {F Q : Slots ℝ} {G : Slots Space}

/-- Signed weak identity on the phase tube, with zero initial term on the
part accessed by the spatial tests. -/
def SignedLaw (t R : ℝ) (D : Set Space) (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (F Q : Slots ℝ) (G : Slots Space) (χ : Space → ℝ) : Prop :=
  ∀ φ : Weight, (∀ i, ContDiff ℝ 2 (φ i)) → (∀ i, HasCompactSupport (φ i)) →
    (∀ i y, φ i (t,y) = 0) →
    (∀ i z, z.1 ∈ Icc 0 t → φ i z ≠ 0 → z.2.1 ∈ D ∩ Function.support χ) →
    (∀ i, Integrable (equation m rate F Q G φ i) (phaseMeasure t R D)) ∧
    (∑ i, ∫ y, equation m rate F Q G φ i y ∂phaseMeasure t R D) = 0

def restrictSlots {X : Type} [SMul ℝ X] (χ : Space → ℝ) (F : Slots X) : Slots X :=
  fun i y => χ y.1.snd • F i y

def restrictTest (χ : Space → ℝ) (φ : Weight) : Weight :=
  fun i z => χ z.2.1 * φ i z

theorem restrict_equation (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (F Q : Slots ℝ) (G : Slots Space) (φ : Weight) (i : Fin 6) (y : XP)
    (c : ContDiff ℝ 2 χ) (s : ContDiff ℝ 2 (φ i))
    (d : F i y ≠ 0 → fderiv ℝ χ y.1.snd = 0) :
    equation m rate F Q G (restrictTest χ φ) i y =
      equation m rate (restrictSlots χ F) (restrictSlots χ Q) (restrictSlots χ G) φ i y := by
  let V := Average.V (m i) y.2
  let p : Domain →L[ℝ] Space :=
    (ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  have j := ((c.differentiable (by norm_num) _).hasFDerivAt.comp (unpack y) p.hasFDerivAt).mul
    ((s.differentiable (by norm_num) (unpack y)).hasFDerivAt)
  have z : fderiv ℝ χ y.1.snd (F i y • V) = 0 := by
    by_cases e : F i y = 0
    · rw [e,zero_smul,map_zero]
    rw [d e]; rfl
  have e : (restrictSlots χ F i y, restrictSlots χ F i y • V, restrictSlots χ G i y) =
      χ y.1.snd • (F i y, F i y • V, G i y) := by
    simp only [restrictSlots,Prod.smul_mk,smul_eq_mul,mul_smul]
  unfold equation
  erw [j.fderiv,e,map_smul]
  change (χ y.1.snd * fderiv ℝ (φ i) (unpack y) (F i y,F i y • V,G i y) +
    φ i (unpack y) * fderiv ℝ χ y.1.snd (F i y • V)) + _ + _ = _
  rw [z]
  simp only [test,lapWeight,restrictTest,Column.lap_scale,restrictSlots,smul_eq_mul]
  unfold V
  ring

theorem equation_local (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (F Q : Slots ℝ) (G : Slots Space) {φ ψ : Weight} {i : Fin 6} {y : XP}
    (e : φ i =ᶠ[𝓝 (unpack y)] ψ i) :
    equation m rate F Q G φ i y = equation m rate F Q G ψ i y := by
  have h := Coordinates.lap_local e
  unfold equation
  rw [e.fderiv_eq]
  unfold test lapWeight
  unfold Column.Change.Wedge.Remove.sliceP unpack at h
  erw [h,e.eq_of_nhds]
  rfl

theorem ray_two (pm : ∀ i, 0 < m i) (e : Smooth b) (ck : ContDiff ℝ 2 K)
    (t : ℝ) (w : Ray) (i : Fin 6) :
    ContDiff ℝ 2 (rayTest K t w (Retarded.multiplier m b w) i) := by
  have z : ContDiff ℝ 2 (Retarded.multiplier m b w i) := by
    have d : ContDiff ℝ 2 (fun p : Space => ((w:Space),p)) := contDiff_const.prodMk contDiff_id
    have h := (normal_smooth pm e i).comp d
    exact h
  have v : ContDiff ℝ 2 (fun z : Domain => t-z.1) := contDiff_const.sub contDiff_fst
  exact (v.mul (ck.comp (show ContDiff ℝ 2 (fun z : Domain =>
    z.2.1 - (t-z.1) • (w:Space)) by fun_prop))).mul (z.comp (contDiff_snd.comp contDiff_snd))

theorem SignedLaw.balance (h : SignedLaw t R D m rate F Q G χ)
    (cc : ContDiff ℝ 2 χ) (cp : IsCompact D)
    (zero : ∀ i, ∀ᵐ y ∂phaseMeasure t R D, F i y ≠ 0 → fderiv ℝ χ y.1.snd = 0)
    (pm : ∀ i, 0 < m i) (e : Smooth b)
    {a : Space} {r : ℝ} (sub : ball a (r+t) ⊆ D)
    (ck : ContDiff ℝ 2 K) (sk : tsupport K ⊆ ball a r) :
    Balance t R D m rate (restrictSlots χ F) (restrictSlots χ Q) (restrictSlots χ G) b K := by
  intro w
  let ψ := rayTest K t w (Retarded.multiplier m b w)
  have s := ray_two pm e ck t w
  obtain ⟨ζ,u,k,l⟩ := Coordinates.plateau
    (isCompact_Icc (a:=0) (b:=t) |>.prod (cp.prod (isCompact_closedBall 0 R)))
  let φ : Weight := fun i z => ζ z * restrictTest χ ψ i z
  have sm (i : Fin 6) : ContDiff ℝ 2 (φ i) :=
    (u.of_le (by simp)).mul ((cc.comp (contDiff_fst.comp contDiff_snd)).mul (s i))
  have van (i : Fin 6) (y : Point) : φ i (t,y) = 0 := by
    simp [φ,restrictTest,ψ,rayTest]
  have inside (i : Fin 6) (z : Domain) (p : z.1 ∈ Icc 0 t) (nz : φ i z ≠ 0) :
      z.2.1 ∈ D ∩ Function.support χ := by
    obtain ⟨a₁,b₁⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).2
    refine ⟨sub ?_,a₁⟩
    have y := sk (subset_tsupport K (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp b₁).1).2)
    rw [mem_ball] at y ⊢
    apply lt_of_le_of_lt (dist_triangle z.2.1 (z.2.1 - (t-z.1) • (w:Space)) a)
    rw [dist_eq_norm,sub_sub_cancel,norm_smul,ray_norm,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.2)]
    linarith [p.1]
  obtain ⟨intg,eq⟩ := h φ sm (fun _ => k.mul_right) van inside
  have ae (i : Fin 6) : equation m rate F Q G φ i =ᵐ[phaseMeasure t R D]
      equation m rate (restrictSlots χ F) (restrictSlots χ Q) (restrictSlots χ G) ψ i := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (section_meas t cp.measurableSet)),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_closedBall),zero i]
      with y a₁ p z
    refine Eq.trans (equation_local (ψ:=restrictTest χ ψ) m rate F Q G ?_)
      (restrict_equation m rate F Q G ψ i y cc (s i) z)
    filter_upwards [l (unpack y) ⟨Ioo_subset_Icc_self a₁.1,a₁.2,p⟩] with z hz
    simp only [φ,hz,one_mul]
  exact ⟨fun i => (intg i).congr (ae i),
    (Finset.sum_congr rfl (fun i _ => integral_congr_ae (ae i).symm)).trans eq⟩
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
