/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularActionCoordinates
public import PlasmaLean.Theory.Circular.RadialGraph
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Positive periodic action graphs bound section regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation Set Control

private def scaled (A B : ℝ) (z : Plane) : ℂ :=
  (z.1/A : ℝ) - (z.2/B : ℝ)*Complex.I

private theorem decompose {A B : ℝ} (ha : A ≠ 0) (hb : B ≠ 0) (z : Plane) :
    z = ‖scaled A B z‖ • ellipse A B (scaled A B z).arg := by
  let w := scaled A B z
  change z = ‖w‖ • ellipse A B w.arg
  ext <;> simp only [ellipse,ellipseX,ellipseY,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · rw [mul_left_comm,Complex.norm_mul_cos_arg]
    simp [w,scaled]
    field_simp
  · rw [mul_left_comm,Complex.norm_mul_sin_arg]
    simp [w,scaled]
    field_simp

private theorem scaled_mul (A B r : ℝ) (z : Plane) :
    scaled A B (r • z) = r * scaled A B z := by
  simp [scaled]
  ring

private theorem scaled_angle {A B : ℝ} (ha : A ≠ 0) (hb : B ≠ 0)
    (α r : ℝ) (hr : 0 < r) : ((scaled A B (r • ellipse A B α)).arg : Real.Angle) = α := by
  rw [scaled_mul,Complex.arg_ofReal_mul hr _]
  have he : scaled A B (ellipse A B α) = (cos α : ℂ) + (sin α : ℂ)*Complex.I := by
    unfold scaled ellipse ellipseX ellipseY
    simp only [mul_div_cancel_left₀ _ ha,neg_mul,neg_div,mul_div_cancel_left₀ _ hb]
    push_cast
    ring
  rw [he]
  exact Complex.arg_cos_add_sin_mul_I_coe_angle α

/-- An action bounded away from zero and continuous across the angular
seam gives the entire frontier of a compact neighborhood of the axis. -/
theorem polar_graph {A B l u : ℝ} (ha : 0 < A) (hb : 0 < B) (hab : A*B=2) (hl : 0 < l)
    {f : ℝ → ℝ} (cf : Continuous f) (per : Function.Periodic f (2*π))
    (bounds : ∀ α, f α ∈ Icc l u) :
    ∃ K : Set Plane, SectionRegion K ∧ frontier K = Set.range (fun α => polarPoint A B (α,f α)) := by
  let r := fun α => ‖polarPoint A B (α,f α)‖
  have hp (α) : 0 < f α := hl.trans_le (bounds α).1
  have rp (α) : 0 < r α := by
    apply norm_pos_iff.mpr
    intro hz
    have he := polar_energy ha hb hab (α,f α) (hp α)
    rw [hz] at he
    exact (hp α).ne (by simpa [energy,ellipseDot] using he)
  have cr : Continuous r := by
    unfold r polarPoint ellipse ellipseX ellipseY
    fun_prop
  have p : Function.Periodic r (2*π) := by
    intro α
    simp [r,polarPoint,ellipse,ellipseX,ellipseY,per α]
  let R : Real.Angle → ℝ := p.lift
  have cR : Continuous R := cr.quotient_liftOn' _
  let ρ := fun z => r (scaled A B z).arg
  have c : ContinuousOn ρ {0}ᶜ := by
    intro z hz
    have hn : scaled A B z ≠ 0 := by
      intro h
      apply hz
      simpa [h] using decompose ha.ne' hb.ne' z
    have w : Continuous (scaled A B) := by unfold scaled; fun_prop
    have h := (Complex.continuousAt_arg_coe_angle hn).comp (x := z) w.continuousAt
    exact (cR.continuousAt.comp h).continuousWithinAt
  obtain ⟨m,hm,hm'⟩ := (isCompact_Icc (a := -π) (b := π)).exists_forall_le'
    cr.continuousOn (fun α _ => rp α)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn cr.continuousOn
  have b (z) : m ≤ ρ z ∧ ρ z ≤ M := by
    have ht := Ioc_subset_Icc_self (scaled A B z).arg_mem_Ioc
    exact ⟨hm' _ ht,(le_abs_self _).trans (hM _ ht)⟩
  have s (a : ℝ) (h : 0 < a) (z : Plane) (_ : z ≠ 0) : ρ (a • z) = ρ z := by
    unfold ρ
    rw [scaled_mul,Complex.arg_ofReal_mul h _]
  obtain ⟨region,front⟩ := radial_graph hm b c s
  refine ⟨_,region,front.trans ?_⟩
  ext z
  constructor
  · intro h
    let α := (scaled A B z).arg
    refine ⟨α,?_⟩
    have hz := decompose ha.ne' hb.ne' z
    change ‖z‖ = ‖√(f α) • ellipse A B α‖ at h
    rw [hz,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at h
    have hn : ‖ellipse A B α‖ ≠ 0 := by
      intro he
      have hh := rp α
      simp [r,polarPoint,norm_smul,he] at hh
    have eq := mul_right_cancel₀ hn h
    change √(f α) • ellipse A B α = z
    rw [← eq]
    exact hz.symm
  · rintro ⟨α,rfl⟩
    change r α = R ((scaled A B (√(f α) • ellipse A B α)).arg : Real.Angle)
    rw [scaled_angle ha.ne' hb.ne' α _ (sqrt_pos.mpr (hp α))]
    rfl

end PlasmaLean.Circular.Construction.Flow
