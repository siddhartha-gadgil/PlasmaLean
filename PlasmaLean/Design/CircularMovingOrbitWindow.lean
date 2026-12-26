/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitDomain

/-! # Banach presentations of Cartesian weak regularity on a compact window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff


open scoped ShapeCoefficient


open AmbientShift

variable {U V K : Set Space} {n : ℕ} {f g : Space → ℝ}

private theorem directional_window (h : WindowL2 V f)
    (a : ∀ i : Fin 3, ∃ g, WindowH V n g ∧ WeakD V f g (coordVec i)) (T : Space) :
    ∃ g, WindowH V n g ∧ WeakD V f g T := by
  choose u hu du using a
  let z (i : Fin 3) := (fun _ : Space => T i) * u i
  have hz (i) : WindowH V n (z i) := (hu i).mul contDiff_const
  refine ⟨z 0 + z 1 + z 2,((hz 0).add (hz 1)).add (hz 2),?_⟩
  intro φ c k sub
  have e (x : Space) : fderiv ℝ φ x T * f x =
      T 0 * (fderiv ℝ φ x (coordVec 0) * f x) + T 1 * (fderiv ℝ φ x (coordVec 1) * f x) +
      T 2 * (fderiv ℝ φ x (coordVec 2) * f x) := by
    have b : T = T 0 • coordVec 0 + T 1 • coordVec 1 + T 2 • coordVec 2 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [b]
    simp only [map_add,map_smul,smul_eq_mul,add_mul,mul_assoc]
  have r (x : Space) : φ x * (z 0 + z 1 + z 2) x =
      T 0 * (φ x * u 0 x) + T 1 * (φ x * u 1 x) + T 2 * (φ x * u 2 x) := by
    simp only [z,Pi.mul_apply,Pi.add_apply]; ring
  have i (j) := (h.test_deriv c k (coordVec j)).const_mul (T j)
  have d (j) := ((hu j).mem.test c.continuous k).const_mul (T j)
  simp_rw [e,r]
  erw [integral_add ((i 0).add (i 1)) (i 2),integral_add (i 0) (i 1),
    integral_add ((d 0).add (d 1)) (d 2),integral_add (d 0) (d 1)]
  simp only [integral_const_mul,du _ φ c k sub,mul_neg,neg_add]

private theorem window_ae (h : WindowH V n f) (e : f =ᵐ[volume.restrict V] g) : WindowH V n g := by
  induction n with
  | zero =>
    intro K cp
    exact (h.mem K cp).ae_eq (e.filter_mono (ae_mono
      (Measure.restrict_mono_set _ inter_subset_left)))
  | succ n ih =>
    refine ⟨ih h.1,fun T => ?_⟩
    obtain ⟨u,m,d⟩ := h.2 T
    refine ⟨u,m,fun φ c k s => ?_⟩
    rw [← d φ c k s]
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [hx]

abbrev ScalarWindow (V : Set Space) := Lp ℝ 2 (volume.restrict V)

private def testWindow (V : Set Space) (φ : Space → ℝ) (c : Continuous φ)
    (k : HasCompactSupport φ) : ScalarWindow V →L[ℝ] ℝ :=
  innerSL ℝ ((c.memLp_of_hasCompactSupport k).toLp φ)

private theorem testWindow_apply (φ : Space → ℝ) (c : Continuous φ)
    (k : HasCompactSupport φ) (v : ScalarWindow V) :
    testWindow V φ c k v = ∫ x in V, φ x * v x := by
  rw [testWindow,innerSL_apply_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(c.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict V)
    k).coeFn_toLp] with x hx
  rw [hx,Real.inner_apply,mul_comm]

private theorem scalar_succ (V : Set Space) (T : Space) (h : V ⊆ K) (cp : IsCompact K)
    (ih : Presented (fun v : ScalarWindow V => WindowH V n v)) :
    Presented (fun v : ScalarWindow V => ∃ g, WindowH V n g ∧ WeakD V v g T) := by
  obtain ⟨X,_,_,_,J,_,e⟩ := ih
  let I := {φ : Space → ℝ // ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ V}
  let d (p : I) (x : Space) := fderiv ℝ p.val x T
  have c (p : I) : Continuous (d p) :=
    (p.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have k (p : I) : HasCompactSupport (d p) := by
    apply (p.property.2.1.fderiv ℝ).mono
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [d,hx]
  let A (p : I) := testWindow V (d p) (c p) (k p)
  let B (p : I) := -(testWindow V p.val p.property.1.continuous p.property.2.1).comp J
  have r (v : ScalarWindow V) (y : X) : (∀ p, A p v = B p y) ↔ WeakD V v (J y) T := by
    simp only [A,B,testWindow_apply,neg_apply,ContinuousLinearMap.comp_apply]
    exact ⟨fun g φ cφ kφ sφ => g ⟨φ,cφ,kφ,sφ⟩,fun g p => g _ p.property.1
      p.property.2.1 p.property.2.2⟩
  have a := Presented.matching A B
  have ee : (fun v : ScalarWindow V => ∃ g, WindowH V n g ∧ WeakD V v g T) =
      (fun v => ∃ y, ∀ p, A p v = B p y) := by
    funext v
    simp_rw [r]
    apply propext
    constructor
    · rintro ⟨g,mg,dg⟩
      have m := mg.mem K cp
      rw [inter_eq_left.mpr h] at m
      obtain ⟨u,hu⟩ := (e (m.toLp g)).mp (window_ae mg m.coeFn_toLp.symm)
      refine ⟨u,fun φ cφ kφ sφ => ?_⟩
      rw [hu,dg φ cφ kφ sφ]
      congr 1
      apply integral_congr_ae
      filter_upwards [m.coeFn_toLp] with x hx
      rw [hx]
    · rintro ⟨y,hy⟩
      exact ⟨J y,(e _).mpr ⟨y,rfl⟩,hy⟩
  rwa [ee]

/-- Local scalar Sobolev regularity on a bounded measurable window admits
a complete graph norm. The proof does not assume uniqueness of a weak
derivative on a set with boundary. -/
theorem scalar_window_presented (h : V ⊆ K) (cp : IsCompact K) (m : ℕ) :
    Presented (fun v : ScalarWindow V => WindowH V m v) := by
  induction m with
  | zero =>
    have e (v : ScalarWindow V) : WindowH V 0 v := fun _ _ =>
      (Lp.memLp v).mono_measure (Measure.restrict_mono_set _ inter_subset_left)
    simpa only [e] using (show Presented (fun _ : ScalarWindow V => True) from Presented.full)
  | succ m ih =>
    have d (i : Fin 3) := scalar_succ V (coordVec i) h cp ih
    let p (v : ScalarWindow V) (i : Fin 3) := ∃ g, WindowH V m g ∧ WeakD V v g (coordVec i)
    have eq : (fun v : ScalarWindow V => WindowH V (m+1) v) =
        (fun v : ScalarWindow V => WindowH V m v ∧ p v 0 ∧ p v 1 ∧ p v 2) := by
      funext v
      apply propext
      exact ⟨fun w => ⟨w.1,w.2 _,w.2 _,w.2 _⟩,fun ⟨w,a,b,c⟩ =>
        ⟨w,directional_window w.mem (by intro i; fin_cases i; exact a; exact b; exact c)⟩⟩
    rw [eq]
    exact ih.inter ((d 0).inter ((d 1).inter (d 2)))

private theorem restrict_window (h : V ⊆ U) :
    ∃ R : ScalarWindow U →L[ℝ] ScalarWindow V, ∀ v, ⇑(R v) =ᵐ[volume.restrict V] ⇑v := by
  have le := Measure.restrict_mono_set volume h
  let r (v : ScalarWindow U) := ((Lp.memLp v).mono_measure le).toLp _
  have e (v : ScalarWindow U) : ⇑(r v) =ᵐ[volume.restrict V] ⇑v :=
    ((Lp.memLp v).mono_measure le).coeFn_toLp
  let R : ScalarWindow U →ₗ[ℝ] ScalarWindow V := {
    toFun := r
    map_add' := by
      intro v w
      apply Lp.ext
      filter_upwards [e (v+w),e v,e w,Lp.coeFn_add (r v) (r w),
        (Lp.coeFn_add v w).filter_mono (ae_mono le)] with x a b c d g
      rw [a,d,g,Pi.add_apply,Pi.add_apply,b,c]
    map_smul' := by
      intro a v
      apply Lp.ext
      simp only [RingHom.id_apply]
      filter_upwards [e (a • v),e v,Lp.coeFn_smul a (r v),
        (Lp.coeFn_smul a v).filter_mono (ae_mono le)] with x b c d g
      rw [b,d,g,Pi.smul_apply,Pi.smul_apply,c] }
  refine ⟨R.mkContinuous 1 ?_,e⟩
  intro v
  rw [one_mul,Lp.norm_def,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top
    ((eLpNorm_congr_ae (e v)).le.trans (eLpNorm_mono_measure _ le))

/-- Local Hⁿ control of every component of a weak gradient is a Banach
regularity domain of the gradient Hilbert space. -/
theorem vector_window_presented (h : V ⊆ K) (cp : IsCompact K) (inc : V ⊆ U) (m : ℕ) :
    Presented (fun v : gradientSpace U => VectorH V m v) := by
  obtain ⟨R,e⟩ := restrict_window inc
  have le := Measure.restrict_mono_set volume inc
  have d (i : Fin 3) : Presented (fun v : gradientSpace U =>
      WindowH V m (fun x => ⟪coordVec i,v.val x⟫)) := by
    let L := (innerSL ℝ (coordVec i)).compLpL 2 (volume.restrict U)
    let J := R.comp (L.comp (gradientSpace U).subtypeL)
    have a (v : gradientSpace U) : ⇑(J v) =ᵐ[volume.restrict V] fun x => ⟪coordVec i,v.val x⟫ :=
      (e (L v.val)).trans (((innerSL ℝ (coordVec i)).coeFn_compLp v.val).filter_mono (ae_mono le))
    have b (v : gradientSpace U) : WindowH V m (fun x => ⟪coordVec i,v.val x⟫) ↔
        WindowH V m (J v) := ⟨fun z => window_ae z (a v).symm,fun z => window_ae z (a v)⟩
    simp_rw [b]
    exact (scalar_window_presented h cp m).preimage J
  let p (v : gradientSpace U) (i : Fin 3) := WindowH V m (fun x => ⟪coordVec i,v.val x⟫)
  have eq : (fun v : gradientSpace U => VectorH V m v) =
      (fun v : gradientSpace U => p v 0 ∧ p v 1 ∧ p v 2) := by
    funext v
    apply propext
    refine ⟨fun g => ⟨g _,g _,g _⟩,?_⟩
    rintro ⟨a,b,c⟩ T
    have comp : T = T 0 • coordVec 0 + T 1 • coordVec 1 + T 2 • coordVec 2 := by
      ext i
      fin_cases i <;> simp
    have z (x : Space) : ⟪T,v.val x⟫ = T 0 * ⟪coordVec 0,v.val x⟫ +
        T 1 * ⟪coordVec 1,v.val x⟫ + T 2 * ⟪coordVec 2,v.val x⟫ := by
      conv_lhs => rw [comp,inner_add_left,inner_add_left,real_inner_smul_left,
        real_inner_smul_left,real_inner_smul_left]
    simp_rw [z]
    exact ((WindowH.mul a (contDiff_const (c := T 0))).add
      (WindowH.mul b (contDiff_const (c := T 1)))).add (WindowH.mul c (contDiff_const (c := T 2)))
  rw [eq]
  exact (d 0).inter ((d 1).inter (d 2))
